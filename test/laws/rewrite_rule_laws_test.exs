# SPDX-FileCopyrightText: 2025 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

defmodule Crux.Laws.RewriteRuleLawsTest do
  @moduledoc false
  use ExUnit.Case, async: true
  use Lynx.Case

  alias Crux.Expression.RewriteRule.AbsorptionLaw
  alias Crux.Expression.RewriteRule.AnnihilatorLaw
  alias Crux.Expression.RewriteRule.AssociativityLaw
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

  # Reference semantics. A variable is true exactly when it appears in `env`.
  # Variables are matched exactly (`=:=`), as the rewrite rules' patterns do.
  # Laws range over every term, so variables of any shape are covered.
  def eval({:and, left, right}, env), do: eval(left, env) and eval(right, env)
  def eval({:or, left, right}, env), do: eval(left, env) or eval(right, env)
  def eval({:not, expr}, env), do: not eval(expr, env)
  def eval(true, _env), do: true
  def eval(false, _env), do: false
  def eval(variable, env), do: member?(variable, env)

  defp member?(variable, [variable | _]), do: true
  defp member?(variable, [_ | rest]), do: member?(variable, rest)
  defp member?(_variable, _), do: false

  # Each rule's `walk/1` is a local rewrite: applied to any expression,
  # the result means the same thing under every assignment. The shared
  # lemmas and tactics behind these proofs live in `rewrite_rules/`.
  laws "rewrite rules preserve meaning" do
    postlude "rewrite_rules"
    cutoff_impls Enumerable, except: [List, Map]
    cutoff Enum.EmptyError

    law negation_law(expr, env),
      expects: eval(NegationLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (negation_sound expr env)"

    law identity_law(expr, env),
      expects: eval(IdentityLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (identity_sound expr env)"

    law annihilator_law(expr, env),
      expects: eval(AnnihilatorLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (annihilator_sound expr env)"

    law absorption_law(expr, env),
      expects: eval(AbsorptionLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (absorption_sound expr env)"

    law associativity_law(expr, env),
      expects: eval(AssociativityLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (associativity_sound expr env)"

    law distributivity_based_simplification_law(expr, env),
      expects: eval(DistributivityBasedSimplificationLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (distributivity_based_simplification_sound expr env)"

    law complement_law(expr, env),
      expects: eval(ComplementLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (complement_sound expr env)"

    law tautology_law(expr, env),
      expects: eval(TautologyLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (tautology_sound expr env)"

    law consensus_theorem(expr, env),
      expects: eval(ConsensusTheorem.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (consensus_theorem_sound expr env)"

    law unit_resolution(expr, env),
      expects: eval(UnitResolution.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (unit_resolution_sound expr env)"

    law de_morgans_law(expr, env),
      expects: eval(DeMorgansLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (de_morgans_sound expr env)"

    law distributive_law(expr, env),
      expects: eval(DistributiveLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact law_of (distributive_sound expr env)"

    law idempotent_law(expr, env),
      expects: eval(IdempotentLaw.walk(expr), env) == eval(expr, env),
      proof: ~LEAN"exact idempotent_law_holds expr env"
  end
end
