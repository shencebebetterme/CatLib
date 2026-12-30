/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:16:33 +08:00
-/
import CatLib.FusionCategory.Pointed.EtaleAction
import CatLib.FusionCategory.Pointed.ReducedRealization

/-! # Pointed parts and their embedding order in arbitrary characteristic -/

open CatLib CatLib.CondensableAlgebraClass CatLib.PointedBraiding CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]

section
variable [FusionCategory k C] [BraidedCategory C]

example (x : CondensableAlgebraClass k C) :
    IsGreatest {z | z.pointedPart = z ∧ z ≤ x} x.pointedPart :=
  isGreatest_pointedPart x

example [CharP k 2] (x : CondensableAlgebraClass k C) :
    fpDim (pointedPart x) = (ordCompl[2] (Nat.card (support x).val) : ℕ) :=
  fpDim_pointedPart 2 x

example (p : ℕ) [CharP k p] (x : CondensableAlgebraClass k C) :
    x.pointedPart = ⊥ ↔ ordCompl[p] (Nat.card (support x).val) = 1 :=
  pointedPart_eq_bot_iff p x

example {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] (ff : F.FullyFaithful)
    (x : CondensableAlgebraClass k C) :
    (mapEmbedding F ff x).pointedPart = mapEmbedding F ff x.pointedPart :=
  pointedPart_mapEmbedding F ff x

example (g : BraidedAutEquivClass k C) (x : CondensableAlgebraClass k C) :
    (g • x).pointedPart = g • x.pointedPart :=
  g.pointedPart_smul x

example [Fintype (SimpleClass C)] :
    Function.Surjective (pointedSupport k C) ↔ (Nat.card (Skeleton C)ˣ : k) ≠ 0 :=
  pointedSupport_surjective_iff
end

section
variable [PointedFusionCategory k C] [BraidedCategory C]

example (H : Subgroup (Skeleton C)ˣ) :
    ((letI := finiteUnits k C
      (fusionForm k C).IsIsotropic H) ∧ (Nat.card H : k) ≠ 0) ↔
      ∃ (A : C) (_ : MonObj A) (a : IsConnectedEtaleAlgebraObject k A),
        a.invertibleSupport = H :=
  exists_etale_iff_isotropic_card k H

end

#print axioms CatLib.CondensableAlgebraClass.pointedCore_gc
#print axioms CatLib.CondensableAlgebraClass.exists_pointed_reduction_iff
#print axioms CatLib.CondensableAlgebraClass.pointedPart_mapEmbedding
#print axioms CatLib.BraidedAutEquivClass.mem_stabilizer_pointedPart_iff
