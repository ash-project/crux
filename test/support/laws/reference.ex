# SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

defmodule Crux.Laws.Reference do
  @moduledoc false

  # Reference semantics for the laws in `test/laws`, whose shared Lean lemmas
  # live in `test/laws/reference`. A variable is true exactly when it appears
  # in `env`. Variables are matched exactly (`=:=`), as the rewrite rules'
  # patterns and `Tseitin`'s map keys do. Laws range over every term, so
  # variables of any shape are covered.

  @doc "Evaluates an expression, treating the variables in `env` as true."
  @spec eval(term(), term()) :: boolean()
  def eval({:and, left, right}, env), do: eval(left, env) and eval(right, env)
  def eval({:or, left, right}, env), do: eval(left, env) or eval(right, env)
  def eval({:not, expr}, env), do: not eval(expr, env)
  def eval(true, _env), do: true
  def eval(false, _env), do: false
  def eval(variable, env), do: member?(variable, env)

  @doc "Whether `variable` is an element of `env`, compared with `=:=`."
  @spec member?(term(), term()) :: boolean()
  def member?(variable, [variable | _]), do: true
  def member?(variable, [_ | rest]), do: member?(variable, rest)
  def member?(_variable, _), do: false
end
