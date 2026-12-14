# SPDX-FileCopyrightText: 2026 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

defmodule Crux.Expression.Walk do
  @moduledoc false
  # The traversals behind `Crux.Expression.prewalk/3` and `postwalk/3`. They
  # live apart from `Crux.Expression` so that `Crux.Expression.RewriteRule`
  # can call them without the two modules calling each other.

  import Crux.Expression, only: [b: 1]

  def prewalk(expression, acc, fun) do
    {expression, acc} = fun.(expression, acc)

    case expression do
      b(left and right) ->
        {left, acc} = prewalk(left, acc, fun)
        {right, acc} = prewalk(right, acc, fun)
        {b(left and right), acc}

      b(left or right) ->
        {left, acc} = prewalk(left, acc, fun)
        {right, acc} = prewalk(right, acc, fun)
        {b(left or right), acc}

      b(not value) ->
        {value, acc} = prewalk(value, acc, fun)
        {b(not value), acc}

      other ->
        {other, acc}
    end
  end

  def postwalk(expression, acc, fun)

  def postwalk(b(left and right), acc, fun) do
    {left, acc} = postwalk(left, acc, fun)
    {right, acc} = postwalk(right, acc, fun)
    fun.(b(left and right), acc)
  end

  def postwalk(b(left or right), acc, fun) do
    {left, acc} = postwalk(left, acc, fun)
    {right, acc} = postwalk(right, acc, fun)
    fun.(b(left or right), acc)
  end

  def postwalk(b(not value), acc, fun) do
    {value, acc} = postwalk(value, acc, fun)
    fun.(b(not value), acc)
  end

  def postwalk(expression, acc, fun) do
    fun.(expression, acc)
  end
end
