# SPDX-FileCopyrightText: 2025 crux contributors <https://github.com/ash-project/crux/graphs/contributors>
#
# SPDX-License-Identifier: MIT

[
  inputs: ["{mix,.formatter}.exs", "{config,lib,test}/**/*.{ex,exs}"],
  plugins: [Styler, DoctestFormatter],
  # Lynx's macros (a test-only dependency, so not `import_deps`).
  locals_without_parens: [
    law: 2,
    laws: 2,
    termination_suffix: 2,
    termination_suffix: 3,
    cutoff: 1,
    cutoff_impls: 1,
    cutoff_impls: 2,
    dynamic: 1,
    prelude: 1,
    postlude: 1
  ]
]
