/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:06:41 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SequentialBraided
public import CatLib.FusionCategory.EtaleExtensions
public import CatLib.FusionCategory.Dimension.Epimorphism

/-! # Successive condensation in fusion categories

For two connected étale algebras the ambient algebra is connected étale.
The carrier dimension formula gives the dimension of the flattened module
directly from the dimensions of the two algebras.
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

/-- Flattening preserves each object's FP dimension because
`FPdim_C(UB) = FPdim_C(A) · FPdim_{C_A⁰}(B)`. -/
theorem fpDim_flattenLocal (M : LocalModules B.X) :
    fusionFPDim k ((G).obj M) = fusionFPDim k M := by
  have hb := ambientEtale k A B
  have pos : 0 < fusionFPDim k (V).X := fusionFPDim_pos_of_nonzero k _ (by
    intro z
    let : Subsingleton (𝟙_ C ⟶ (V).X) := ⟨fun f g => z.eq_of_tgt f g⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans hb.2))
  apply mul_left_cancel₀ pos.ne'
  calc
    _ = fusionFPDim k M.obj.A.obj.A := (fpDim_carrier k (V).X hb ((G).obj M)).symm
    _ = fusionFPDim k A * fusionFPDim k M.obj.A := fpDim_carrier k A fa.out M.obj.A
    _ = _ := by
      rw [fpDim_carrier k B.X fb.out M, ← mul_assoc, ← fpDim_carrier k A fa.out B.X]
      rfl

end Sequential
end LocalModules
end CatLib
