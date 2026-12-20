import Lake
open Lake DSL

package digest1

-- Core comparison/check modules are precompiled so `native_decide` runs as native code.
lean_lib Core where precompileModules := true
lean_lib Compare where precompileModules := true
lean_lib Tables
lean_lib Diag where precompileModules := true
lean_lib DiagChecks
lean_lib Return
lean_lib Late
lean_lib Cap
lean_lib BaseLib where precompileModules := true
lean_lib Base
lean_lib Descent
lean_lib Embed
@[default_target] lean_lib Cand
