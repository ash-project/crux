# SPDX-FileCopyrightText: 2025 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

# Formal proofs in test/laws need Lean (via Elan) and take minutes to verify
# uncached, so they only run on request: `mix test --only laws`.
ExUnit.start(exclude: [:laws])
