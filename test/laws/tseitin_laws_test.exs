# SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

defmodule Crux.Laws.TseitinLawsTest do
  @moduledoc false
  use ExUnit.Case, async: true
  use Lynx.Case

  import Crux.Laws.Reference, only: [eval: 2, member?: 2]

  alias Crux.Formula.Tseitin

  @moduletag timeout: :infinity

  # A model is the list of the ids that are true. A clause is satisfied when
  # one of its literals is: `id` when `id` is true, `-id` when it is not.
  def satisfies?([clause | rest], model), do: clause_true?(clause, model) and satisfies?(rest, model)
  def satisfies?([], _model), do: true

  defp clause_true?([literal | rest], model), do: literal_true?(literal, model) or clause_true?(rest, model)
  defp clause_true?([], _model), do: false

  defp literal_true?(literal, model) when literal > 0, do: member?(literal, model)
  defp literal_true?(literal, model), do: not member?(-literal, model)

  # The model gives each user variable the value `env` gives it.
  def agrees?(bindings, model, env), do: agrees_on?(Map.to_list(bindings), model, env)

  defp agrees_on?([{id, variable} | rest], model, env),
    do: member?(id, model) == member?(variable, env) and agrees_on?(rest, model, env)

  defp agrees_on?([], _model, _env), do: true

  # A model that extends `env` to the auxiliaries: it numbers ids the way
  # `Tseitin` does and makes each auxiliary take the value of the
  # subexpression it stands for. Nothing about it is trusted: the
  # completeness law only holds if it really is such a model.
  def witness(expr, env) do
    {_value, {_seen, _next, model}} = witness(expr, env, {%{}, 1, []})
    model
  end

  defp witness(true, _env, state), do: allocate(true, state)
  defp witness(false, _env, state), do: allocate(false, state)

  defp witness({:not, expr}, env, state) do
    {value, state} = witness(expr, env, state)
    {not value, state}
  end

  defp witness({:and, left, right}, env, state) do
    {left, state} = witness(left, env, state)
    {right, state} = witness(right, env, state)
    allocate(left and right, state)
  end

  defp witness({:or, left, right}, env, state) do
    {left, state} = witness(left, env, state)
    {right, state} = witness(right, env, state)
    allocate(left or right, state)
  end

  defp witness(variable, env, {seen, next, model} = state) do
    value = member?(variable, env)

    if Map.has_key?(seen, variable) do
      {value, state}
    else
      allocate(value, {Map.put(seen, variable, next), next, model})
    end
  end

  defp allocate(value, {seen, next, model}) do
    {value, {seen, next + 1, if(value, do: [next | model], else: model)}}
  end

  laws "the Tseitin encoding is equisatisfiable" do
    postlude ["reference", "tseitin"]
    # `MapSet.new/1` and `Enum.reverse/1` go through `Enum`, but only ever
    # on lists, so other `Enumerable` implementations and `Range` stay out.
    cutoff_impls Enumerable, except: [List]
    cutoff Range

    # Soundness: a model of the CNF, read through `bindings`, satisfies the
    # expression. So every solution the solver finds is a real one.
    law models_satisfy_the_expression(expr, env, model),
      ensures:
        (
          formula = Tseitin.transform(expr)

          not (satisfies?(formula.cnf, model) and agrees?(formula.bindings, model, env)) or
            eval(expr, env)
        ),
      proof: ~LEAN"exact ⟨0, fun _ _ => models_satisfy _ expr env model⟩"

    # Completeness: every assignment of the user variables extends to one
    # that satisfies all the auxiliary definitions, and that satisfies the
    # whole CNF exactly when it satisfies the expression. So no solution is
    # missed, and the root can be negated while the definitions stay.
    law every_assignment_extends(expr, env),
      ensures:
        (
          formula = Tseitin.transform(expr)
          model = witness(expr, env)

          agrees?(formula.bindings, model, env) and satisfies?(formula.definitions, model) and
            satisfies?(formula.cnf, model) == eval(expr, env)
        ),
      proof: ~LEAN"exact ⟨0, fun _ _ => every_assignment _ expr env⟩"
  end
end
