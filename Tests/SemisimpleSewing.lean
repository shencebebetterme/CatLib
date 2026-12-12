import CatLib.CategoryTheory.Linear.SemisimpleSewingRigid
import CatLib.CategoryTheory.Linear.SemisimpleSewingTrace
import CatLib.CategoryTheory.Semisimple.Closure
import CatLib.TensorCategory.Pivotal.Hierarchy
import CatLib.ModularFunctor.SurfaceBlocks

/-! # Client for factorization, cutting a seam and the trace-dual tensor -/

noncomputable section
open CategoryTheory Limits MonoidalCategory CatLib CatLib.Semisimple
open scoped Classical TensorProduct DirectSum ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] {C : Type*} [Category* C]

section Linear
variable [Abelian C] [Linear k C] (split : IsSplit k C) (i : SimpleClass C)

-- The off-diagonal matrix unit in two copies of the same simple.
example :
    let V := fun _ : Fin 2 => i.rep
    let ss := IsFiniteSemisimple.of_simples V (fun _ => inferInstance)
    let e := compositionEquiv k split ss (biproduct V)
    e.symm (biproduct.π V 0 ≫ biproduct.ι V 1) =
      channel k i (biproduct.π V 0) (biproduct.ι V 1) := by
  dsimp only
  rw [LinearEquiv.symm_apply_eq]
  exact (compositionEquiv_channel k split _ i _ _).symm

-- Repeated labels retain distinct matrix units.
example :
    let V := fun _ : Fin 2 => i.rep
    summandι (Iso.refl (biproduct V)) (0 : Fin 2) ≫
      summandπ (Iso.refl (biproduct V)) (1 : Fin 2) = 0 := by
  exact summandι_π_ne _ (by decide)

example : (compositionEquiv k split (IsFiniteSemisimple.of_simple i.rep) i.rep).symm (𝟙 i.rep) =
    channel k i (𝟙 i.rep) (𝟙 i.rep) := by
  rw [LinearEquiv.symm_apply_eq]
  simp

include split in
example : Subsingleton (Channels k i.rep (0 : C)) := by
  refine ⟨fun a b => (compositionEquiv k split (IsFiniteSemisimple.of_simple i.rep)
    (0 : C)).injective ?_⟩
  exact (isZero_zero C).eq_of_tgt _ _

end Linear

section Rigid
variable [Abelian C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] (split : IsSplit k C) (A B : C)
    [HasLeftDual B] (ss : IsFiniteSemisimple (ᘁB : C))

example (i : SimpleClass C) (f : 𝟙_ C ⟶ A ⊗ (i.repᘁ : C)) (g : 𝟙_ C ⟶ i.rep ⊗ B) :
    (sewingEquiv k split A B ss).symm (g ≫ bendLast k i.rep (i.repᘁ : C) A f ▷ B) =
      cutBlock k i f g := by
  rw [LinearEquiv.symm_apply_eq, sewingEquiv_cutBlock]

-- A single simple label contributes two terms when it occurs twice in ᘁB.
example (i : SimpleClass C) (e : (ᘁB : C) ≅ biproduct (fun _ : Fin 2 => i.rep))
    (f : 𝟙_ C ⟶ A ⊗ B) :
    let v := fun a : Fin 2 => cutBlock k i
      ((bendLast k i.rep (i.repᘁ : C) A).symm
        (summandι e a ≫ bendLast k (ᘁB : C) B A f))
      ((bendLast k (ᘁB : C) B i.rep).symm (summandπ e a))
    (sewingEquiv k split A B ss).symm f = v 0 + v 1 := by
  rw [sewingEquiv_symm_apply k split ss (s := fun _ : Fin 2 => i)
    (summandπ e) (summandι e) (summand_total e), Fin.sum_univ_two]

include split ss in
example [LocallyFinite k C] [Fintype (SimpleClass C)] :
    Module.finrank k (𝟙_ C ⟶ A ⊗ B) =
      ∑ i : SimpleClass C, Module.finrank k (𝟙_ C ⟶ A ⊗ (i.repᘁ : C)) *
        Module.finrank k (𝟙_ C ⟶ i.rep ⊗ B) :=
  ModularFunctor.sewing_finrank (fun i : SimpleClass C => 𝟙_ C ⟶ A ⊗ (i.repᘁ : C))
    (fun i : SimpleClass C => 𝟙_ C ⟶ i.rep ⊗ B) (sewingEquiv k split A B ss)

end Rigid

section Spherical
variable [IsAlgClosed k] [SphericalFusionCategory k C] (X Y : C)

example : (tracePairing k (PivotalCategory.pivotal (C := C)).iso X Y).IsPerfPair := inferInstance

example (f : X ⟶ Y) :
    traceContraction k (PivotalCategory.pivotal (C := C)).iso X Y
      (inverseTraceTensor k (PivotalCategory.pivotal (C := C)).iso X Y) f = f := by
  rw [contract_inverseTraceTensor]
  rfl

end Spherical

#print axioms summandι_π_self
#print axioms summandι_π_ne
#print axioms summand_total
#print axioms channel_slide
#print axioms CatLib.Semisimple.compositionEquiv
#print axioms compositionEquiv_symm_apply
#print axioms composeChannels_natural
#print axioms sewingEquiv
#print axioms sewingEquiv_contraction
#print axioms sewingEquiv_symm_apply
#print axioms sewingEquiv_natural
#print axioms tracePairing_isPerfPair
#print axioms inverseTraceTensor_eq_sum
#print axioms contract_inverseTraceTensor
