/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:48:34 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Reconstruction
public import CatLib.TensorCategory.Module.InducedUnitTransport
public import CatLib.TensorCategory.Center.PrescribedMorita
public import CatLib.TensorCategory.Module.FullCenterMorita

/-! # The full center criterion in finite tensor categories -/

@[expose] public section
noncomputable section
namespace CatLib.FullCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory MonObj
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    (A B : Mon C)
local notation "M" => RightModules A.X
local notation "D" => DualModuleCategory C (RightModules A.X) k

section
local instance finiteModules (X : Mon C) : FiniteAbelianCategory k (RightModules X.X) :=
  RightModules.finiteAbelian_of_preservesFiniteColimits k X.X
local instance linearModules (X : Mon C) : LinearModuleCategory C (RightModules X.X) k :=
  Bimodule.linearModuleCategory k X
attribute [local instance] actionLeft_preservesFiniteColimits ActionEnd.additiveRight

omit [IsAlgClosed k] in
/-- The universal full center of an algebra represents the natural
central operations on its finite module category. -/
theorem adjointAlgebra_iso (P : FullCenter A.X) :
    Nonempty (Mon.mk P.obj ≅ TensorFunctor.inducedUnitAlgebra (ActionEnd.liftAdj k C (M))) := by
  apply TensorFunctor.induced_of_universal _ _ (dualEvaluation k P)
  · intro Z
    have w : (fun f : Z ⟶ P.obj =>
        (centerAction C (M) k ⋙ Center.forget (D)).map f ≫ dualEvaluation k P) =
        ⇑(dualHomEquiv k P Z) := funext fun f => (dualHomEquiv_apply k P f).symm
    rw [w]
    exact (dualHomEquiv k P Z).bijective
  · change (𝟙 _ ≫ (Functor.LaxMonoidal.μ (centerAction C (M) k) P.obj P.obj).f) ≫
      ((centerAction C (M) k).map μ[P.obj]).f ≫ dualEvaluation k P = _
    rw [Category.id_comp,← Category.assoc]
    exact dualEvaluation_mul k P

variable [Simple ((Bimodule.toActionModules A A).obj (Bimod.regular A))]
    [Simple ((Bimodule.toActionModules B B).obj (Bimod.regular B))]

omit [IsAlgClosed k] in
private theorem hasSimple {N : Type*} [Category* N] [Abelian N] [Linear k N]
    [FiniteAbelianCategory k N] (nz : ∃ n : N, ¬ IsZero n) : Nonempty (SimpleClass N) := by
  obtain ⟨n,h⟩ := nz
  obtain ⟨i,_⟩ := (LocallyFinite.finite_length (k := k) n).exists_epi_simple h
  exact ⟨i⟩

theorem indecomposable_of_simple :
    IsIndecomposableModuleCategory k C (M) ∧ Nonempty (SimpleClass (M)) := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k A.X
  let := Bimodule.linearModuleCategory k A
  let := Bimodule.finiteTensorOfSimple k A
  let := FiniteTensorCategory.reverseTensor k (D)
  let P := (𝟭 (D)ᴹᵒᵖ).asEquivalence
  let : P.functor.Monoidal := (inferInstance : (𝟭 (D)ᴹᵒᵖ).Monoidal)
  let : P.functor.Linear k := (inferInstance : (𝟭 (D)ᴹᵒᵖ).Linear k)
  let e := MoritaDualEquivalence.ofReverse (C := C) («M» := M) k P
  exact ⟨e.indecomposable_of_finiteTensor (Bimodule.exact_of_simple k A),hasSimple k e.exists_nonzero⟩

variable (P : FullCenter A.X) (Q : FullCenter B.X)
local notation "U" => Center.forget C

/-- The nonsemisimple converse only requires the underlying algebra
isomorphism. The two Morita bimodules are inverse under relative tensor. -/
theorem finite_morita_of_underlyingIso
    (e : (U).mapMon.obj (Mon.mk P.obj) ≅ (U).mapMon.obj (Mon.mk Q.obj)) :
    AlgebraMoritaEquivalent A B := by
  obtain ⟨x,_⟩ := indecomposable_of_simple k A
  obtain ⟨y,n⟩ := indecomposable_of_simple k B
  obtain ⟨i⟩ := adjointAlgebra_iso k A P
  obtain ⟨j⟩ := adjointAlgebra_iso k B Q
  apply (algebraMoritaEquivalent_iff A B).mpr
  exact ActionEnd.reconstruct (Bimodule.exact_of_simple k A) (Bimodule.exact_of_simple k B)
    x y ((U).mapMon.mapIso i.symm ≪≫ e ≪≫ (U).mapMon.mapIso j)

/-- Full centers classify simple algebras up to Morita equivalence in
any finite tensor category over an algebraically closed field. -/
theorem finite_morita_iff :
    AlgebraMoritaEquivalent A B ↔ Nonempty (CommMon.mk P.obj ≅ CommMon.mk Q.obj) := by
  refine ⟨algebraIso_of_morita P Q,fun ⟨i⟩ => ?_⟩
  exact finite_morita_of_underlyingIso k A B P Q
    ((U).mapMon.mapIso ((CommMon.forget₂Mon _).mapIso i))

theorem finite_morita_iff_underlying :
    AlgebraMoritaEquivalent A B ↔
      Nonempty ((U).mapMon.obj (Mon.mk P.obj) ≅ (U).mapMon.obj (Mon.mk Q.obj)) := by
  refine ⟨fun w => ?_, fun ⟨i⟩ => finite_morita_of_underlyingIso k A B P Q i⟩
  obtain ⟨i⟩ := (finite_morita_iff k A B P Q).mp w
  exact ⟨(U).mapMon.mapIso ((CommMon.forget₂Mon _).mapIso i)⟩

/-- The canonical equalizer model of the full center. -/
def ofFinite : FullCenter A.X := by
  let := CentralEnd.finiteTensor k C
  exact ofAdjunction A.X (CentralEnd.finiteAdjunction k C).2

theorem finite_morita_iff_fullCenter :
    AlgebraMoritaEquivalent A B ↔
      Nonempty (CommMon.mk (ofFinite k A).obj ≅ CommMon.mk (ofFinite k B).obj) :=
  finite_morita_iff k A B _ _

end

end CatLib.FullCenter
