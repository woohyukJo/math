import Lake
open Lake DSL

package dr where

@[default_target]
lean_lib DRCore where
  precompileModules := true

@[default_target]
lean_lib DRPhase where

@[default_target]
lean_lib DRCert where

@[default_target]
lean_lib DRLap where

@[default_target]
lean_lib DRDensity where

@[default_target]
lean_lib DRCand where

@[default_target]
lean_lib DRCompare where
  precompileModules := true

@[default_target]
lean_lib DRKernel where

@[default_target]
lean_lib DRBarrier where

@[default_target]
lean_lib DRCarry where

@[default_target]
lean_lib DRFwd where

@[default_target]
lean_lib DRBaseKernel where

@[default_target]
lean_lib DRBaseProp where

@[default_target]
lean_lib DRBaseSound where

@[default_target]
lean_lib DRBaseChain where

@[default_target]
lean_lib DRBase where

@[default_target]
lean_lib DRMid where

@[default_target]
lean_lib DRShort where

@[default_target]
lean_lib DRDiag where
  precompileModules := true

@[default_target]
lean_lib DRReturn where

@[default_target]
lean_lib DRCap where

@[default_target]
lean_lib DRTwo where

@[default_target]
lean_lib DRSigned where

@[default_target]
lean_lib DRDescent where

@[default_target]
lean_lib Statement where

@[default_target]
lean_lib Main where
