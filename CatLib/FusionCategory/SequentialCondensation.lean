/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:06:41 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SequentialBraided
public import CatLib.FusionCategory.EtaleExtensions
import CatLib.FusionCategory.Dimension.TensorFunctor

/-! # Successive condensation in fusion categories

For two connected étale algebras the ambient algebra is connected étale.
The monoidal equivalence preserves the dimension of every local module.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

namespace LocalModules
namespace Sequential
variable [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]
  [fa : Fact (IsConnectedEtaleAlgebraObject k A)]
local instance baseFusion : BraidedFusionCategory k (LocalModules A) := braidedFusion k A fa.out
local instance baseRigid : RigidCategory (LocalModules A) := (braidedFusion k A fa.out).rigid
variable (B : CommMon (LocalModules A)) [fb : Fact (connectedEtale k (LocalModules A) B)]
local notation "V" => Functor.obj (ambientAlgebra A) B
local notation "G" => flattenLocal A B
local instance relComm : IsCommMonObj B.X := B.comm
local instance ambComm : IsCommMonObj (V).X := (V).comm

include fa fb in
omit [IsAlgClosed k] in
theorem ambientEtale : IsConnectedEtaleAlgebraObject k (V).X :=
  (ambientAlgebra_connectedEtale_iff k A fa.out.1.2 B).mpr fb.out

local instance relFusion : BraidedFusionCategory k (LocalModules B.X) := braidedFusion k B.X fb.out
local instance relRigid : RigidCategory (LocalModules B.X) := (braidedFusion k B.X fb.out).rigid
local instance ambFusion : BraidedFusionCategory k (LocalModules (V).X) :=
  braidedFusion k (V).X (ambientEtale k A B)
local instance ambRigid : RigidCategory (LocalModules (V).X) :=
  (braidedFusion k (V).X (ambientEtale k A B)).rigid

/-- Flattening preserves FP dimension as a tensor functor. -/
theorem fpDim_flattenLocal (M : LocalModules B.X) :
    fusionFPDim k ((G).obj M) = fusionFPDim k M :=
  fusionFPDim_monoidal k (G) M

end Sequential
end LocalModules
end CatLib
