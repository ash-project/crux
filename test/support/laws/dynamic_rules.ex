# SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

defmodule Crux.Laws.DynamicRules do
  @moduledoc false

  @doc """
  Declares, with `Lynx.Case.dynamic/1`, the callbacks of each rule that
  `Crux.Expression.RewriteRule.apply/2` calls by module name.
  """
  defmacro dynamic_rules(rules) do
    for rule <- rules,
        {name, arity} <- [walk_stateful: 2, exclusive?: 0, type: 0, needs_reapplication?: 0] do
      rule = Macro.expand(rule, __CALLER__)

      quote do
        dynamic(&(unquote(rule).unquote(name) / unquote(arity)))
      end
    end
  end
end
