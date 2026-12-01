# SPDX-FileCopyrightText: 2025 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

defmodule Crux.Lists do
  @moduledoc false

  # List helpers missing from `:lists`.
  #
  # Crux only ever traverses lists, so it uses `:lists` and these helpers
  # rather than `Enum`. That keeps protocol dispatch (and every consolidated
  # `Enumerable` implementation) out of the code that the formal proofs in
  # `test/laws` translate and reason about.

  @doc """
  Removes duplicates, keeping the first occurrence of each element.

  Elements are compared exactly, as `Enum.uniq/1` does.
  """
  @spec uniq(list(elem)) :: list(elem) when elem: term()
  def uniq(list), do: uniq(list, %{})

  defp uniq([head | tail], seen) when is_map_key(seen, head), do: uniq(tail, seen)
  defp uniq([head | tail], seen), do: [head | uniq(tail, Map.put(seen, head, true))]
  defp uniq([], _seen), do: []

  @doc """
  Returns a map whose keys are the elements of `list`, for membership checks.
  """
  @spec set(list(elem)) :: %{elem => true} when elem: term()
  def set(list), do: :lists.foldl(&Map.put(&2, &1, true), %{}, list)
end
