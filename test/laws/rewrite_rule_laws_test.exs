# SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

defmodule Crux.Laws.RewriteRuleLawsTest do
  @moduledoc false
  use ExUnit.Case, async: true
  use Lynx.Case

  import Crux.Laws.DynamicRules, only: [dynamic_rules: 1]
  import Crux.Laws.Reference, only: [eval: 2]

  alias Crux.Expression
  alias Crux.Expression.RewriteRule.AbsorptionLaw
  alias Crux.Expression.RewriteRule.AnnihilatorLaw
  alias Crux.Expression.RewriteRule.AssociativityLaw
  alias Crux.Expression.RewriteRule.CommutativityLaw
  alias Crux.Expression.RewriteRule.ComplementLaw
  alias Crux.Expression.RewriteRule.ConsensusTheorem
  alias Crux.Expression.RewriteRule.DeMorgansLaw
  alias Crux.Expression.RewriteRule.DistributiveLaw
  alias Crux.Expression.RewriteRule.DistributivityBasedSimplificationLaw
  alias Crux.Expression.RewriteRule.IdempotentLaw
  alias Crux.Expression.RewriteRule.IdentityLaw
  alias Crux.Expression.RewriteRule.NegationLaw
  alias Crux.Expression.RewriteRule.TautologyLaw
  alias Crux.Expression.RewriteRule.UnitResolution

  # The first, uncached verification of these proofs takes several minutes.
  @moduletag timeout: :infinity

  # Each rule's `walk/1` is a local rewrite: applied to any expression,
  # the result means the same thing under every assignment. The shared
  # lemmas and tactics behind these proofs live in `rewrite_rules/`.
  laws "rewrite rules preserve meaning" do
    postlude ["reference", "rewrite_rules"]
    cutoff_impls Enumerable, except: [List]
    cutoff Enum.EmptyError
    cutoff Range
    cutoff &Enum.sort/2

    # `RewriteRule.apply/2` calls each rule through its module name.
    dynamic_rules([
      AbsorptionLaw,
      AnnihilatorLaw,
      AssociativityLaw,
      CommutativityLaw,
      ComplementLaw,
      ConsensusTheorem,
      DeMorgansLaw,
      DistributiveLaw,
      DistributivityBasedSimplificationLaw,
      IdempotentLaw,
      IdentityLaw,
      NegationLaw,
      TautologyLaw,
      UnitResolution
    ])

    law negation_law(expr, env),
      ensures: eval(NegationLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (negation_sound expr env)"

    law identity_law(expr, env),
      ensures: eval(IdentityLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (identity_sound expr env)"

    law annihilator_law(expr, env),
      ensures: eval(AnnihilatorLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (annihilator_sound expr env)"

    law absorption_law(expr, env),
      ensures: eval(AbsorptionLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (absorption_sound expr env)"

    law associativity_law(expr, env),
      ensures: eval(AssociativityLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (associativity_sound expr env)"

    law distributivity_based_simplification_law(expr, env),
      ensures: eval(DistributivityBasedSimplificationLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (distributivity_based_simplification_sound expr env)"

    law complement_law(expr, env),
      ensures: eval(ComplementLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (complement_sound expr env)"

    law tautology_law(expr, env),
      ensures: eval(TautologyLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (tautology_sound expr env)"

    law consensus_theorem(expr, env),
      ensures: eval(ConsensusTheorem.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (consensus_theorem_sound expr env)"

    law unit_resolution(expr, env),
      ensures: eval(UnitResolution.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (unit_resolution_sound expr env)"

    law de_morgans_law(expr, env),
      ensures: eval(DeMorgansLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (de_morgans_sound expr env)"

    law distributive_law(expr, env),
      ensures: eval(DistributiveLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (distributive_sound expr env)"

    law idempotent_law(expr, env),
      ensures: eval(IdempotentLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact idempotent_law_holds expr env"

    # `to_cnf/1` applies the rules above to the whole expression, rerunning
    # De Morgan's and the distributive law until nothing changes. It
    # returns, for every term, and means what its input means.
    law to_cnf_preserves_meaning(expr, env),
      ensures: eval(Expression.to_cnf(expr), env) == eval(expr, env),
      proof: ~LEAN"exact to_cnf_law expr env"

    law to_cnf_is_in_cnf(expr),
      ensures: Expression.in_cnf?(Expression.to_cnf(expr)),
      proof: ~LEAN"exact to_cnf_in_cnf_law expr"

    # `simplify/1` applies the simplification rules above to the whole
    # expression, rerunning them together until nothing changes. It returns,
    # for every term, and means what its input means.
    law simplify_preserves_meaning(expr, env),
      ensures: eval(Expression.simplify(expr), env) == eval(expr, env),
      proof: ~LEAN"exact simplify_law expr env"

    law commutativity_law(expr, env),
      ensures: eval(CommutativityLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (commutativity_sound expr env)"

    # `balance/1` applies `CommutativityLaw` once to the whole expression,
    # sorting the operands of every `and` and `or`. It means what its input
    # means, a second pass changes nothing, and swapping the operands of the
    # root gives the same result.
    law balance_preserves_meaning(expr, env),
      ensures: eval(Expression.balance(expr), env) == eval(expr, env),
      proof: ~LEAN"exact balance_law expr env"

    law balance_is_idempotent(expr),
      ensures: Expression.balance(Expression.balance(expr)) == Expression.balance(expr),
      proof: ~LEAN"exact balance_idempotent_law expr"

    law balance_ignores_operand_order(left, right),
      ensures:
        Expression.balance({:and, left, right}) == Expression.balance({:and, right, left}) and
          Expression.balance({:or, left, right}) == Expression.balance({:or, right, left}),
      proof: ~LEAN"exact balance_swap_law left right"
  end
end
