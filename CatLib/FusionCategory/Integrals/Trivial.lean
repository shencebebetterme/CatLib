/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:16:23 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Operator
public import CatLib.TensorCategory.ExactSequence.Normal

/-! # Objects with trivial adjoint action -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
variable [IsAlgClosed k]
attribute [local instance] Abelian.hasFiniteBiproducts

omit [IsAlgClosed k] in
include k in
private theorem projective_parameter (Y S : C) [Simple S] :
    ∃ (T : C) (_ : Projective T) (q : T ⊗ S ⟶ Y), Epi q := by
  let := RingCategory.simpleUnit (C := C) k
  let := (coevaluation_mono_evaluation_epi S (Sᘁ) (id_nonzero _)).2
  let := (tensorLeftAdjunction (ᘁY) Y).isLeftAdjoint
  let T := Projective.over (Y ⊗ (Sᘁ : C))
  let t := Projective.π (Y ⊗ (Sᘁ : C))
  let : Epi (t ▷ S) := inferInstanceAs (Epi ((tensorRight S).map t))
  let : Epi (Y ◁ ε_ S (Sᘁ)) := inferInstanceAs (Epi ((tensorLeft Y).map (ε_ S (Sᘁ))))
  exact ⟨T,inferInstance,t ▷ S ≫ (α_ _ _ _).hom ≫ Y ◁ ε_ S (Sᘁ) ≫ (ρ_ Y).hom,inferInstance⟩

variable (P : SimpleProjectiveCovers C) (i : SimpleClass C) {X : C}
  (triv : adjointAction k a X = a.counit.app (𝟙_ C) ▷ X ≫ (λ_ X).hom)

include triv in
/-- A map from a projective cover into a trivial representation of the adjoint
algebra kills its radical. For a nonunit simple it kills the entire cover. -/
theorem kills_cover (f : P.obj i ⟶ X) {Y : C} (g : Y ⟶ P.obj i)
    (hg : (Nonempty (i.rep ≅ 𝟙_ C)) → g ≫ P.π i = 0) : g ≫ f = 0 := by
  classical
  let := RingCategory.simpleUnit (C := C) k
  let j := SimpleClass.of (𝟙_ C)
  let e := SimpleClass.repOfIso (𝟙_ C)
  obtain ⟨T,hT,r,hr⟩ := projective_parameter k Y i.rep
  let w : ∀ z : SimpleClass C, T ⊗ z.rep ⟶ P.obj z ⊗ 𝟙_ C :=
    Function.update (fun _ => 0) i (r ≫ g ≫ (ρ_ _).inv)
  let s := split_of_isAlgClosed C k
  obtain ⟨b,hb⟩ := (actionCoordinates k a P s T).surjective w
  have bj : b ▷ j.rep ≫ adjointAction k a j.rep = 0 := by
    rw [← actionCoordinates_head k a P s, hb]
    by_cases h : i = j
    · subst i
      simp [w,hg ⟨e⟩]
    · simp [w,Ne.symm h]
  have be : b ≫ ε₀ = 0 := by
    have hn : A ◁ e.hom ≫ adjointAction k a (𝟙_ C) = adjointAction k a j.rep ≫ e.hom :=
      (transferFamily (I.obj (𝟙_ C)) ε₀).naturality e.hom
    apply (cancel_epi (ρ_ T).hom).mp
    rw [← rightUnitor_naturality_assoc, ← adjointAction_one, comp_zero]
    apply (cancel_epi (T ◁ e.hom)).mp
    rw [whisker_exchange_assoc, hn, ← assoc, bj, zero_comp, comp_zero]
  have zero :
      (CentralEnd.inductionHomEquiv k a T (𝟙_ C) b).app (P.obj i) ≫ (ρ_ _).hom ≫ f = 0 := by
    have hn : A ◁ f ≫ adjointAction k a X = adjointAction k a (P.obj i) ≫ f :=
      (transferFamily (I.obj (𝟙_ C)) ε₀).naturality f
    rw [← assoc, inductionHomEquiv_action, assoc, ← hn, triv, ← whisker_exchange_assoc,
      ← comp_whiskerRight_assoc, be]
    simp
  let := (P.isCover i).epi
  let := projective_tensor_right T i.rep
  let : Epi (T ◁ P.π i) := inferInstanceAs (Epi ((tensorLeft T).map (P.π i)))
  let d := Projective.factorThru (𝟙 (T ⊗ i.rep)) (T ◁ P.π i)
  have hi := congrFun hb i
  change d ≫ (CentralEnd.inductionHomEquiv k a T (𝟙_ C) b).app (P.obj i) = w i at hi
  have hi' := congrArg (· ≫ (ρ_ (P.obj i)).hom ≫ f) hi
  rw [assoc,zero,comp_zero] at hi'
  apply (cancel_epi r).mp
  simpa [w] using hi'.symm

include triv in
theorem trivial_of_action : IsSumOfTensorUnits X := by
  let P := SimpleProjectiveCovers.choose k C
  obtain ⟨V,i,n,p,mi,ep,lift⟩ := IsNormalTensorFunctor.exists_trace k (𝟙_ C) X
  have v : IsSumOfTensorUnits V :=
    (IsSumOfTensorUnits.sum (V := fun _ : Fin n => 𝟙_ C) fun _ =>
      IsSumOfTensorUnits.unit).quotient k p
  have z : IsZero (cokernel i) := by
    by_contra nz
    obtain ⟨S,hS,x,hx⟩ := (LocallyFinite.finite_length (k := k) (cokernel i)).exists_simple_mono nz
    let j := SimpleClass.of S
    let := (P.isCover j).projective
    let := (P.isCover j).epi
    let q := P.π j ≫ (SimpleClass.repOfIso S).hom
    let b := Projective.factorThru (q ≫ x) (cokernel.π i)
    have hb : b ≫ cokernel.π i = q ≫ x := Projective.factorThru_comp _ _
    have eq : b ≫ cokernel.π i = 0 := by
      by_cases h : Nonempty (j.rep ≅ 𝟙_ C)
      · obtain ⟨e⟩ := h
        let d := Abelian.epiDesc (P.π j) b (kills_cover k a P j triv b (kernel.ι _) (fun _ => kernel.condition _))
        obtain ⟨r,hr⟩ := lift (e.inv ≫ d)
        have hfac : P.π j ≫ d = b := Abelian.comp_epiDesc _ _ _
        rw [← hfac, assoc, ← Iso.hom_inv_id_assoc e d, ← hr, assoc, assoc, cokernel.condition]
        simp
      · have bz := kills_cover k a P j triv b (𝟙 _) (fun e => (h e).elim)
        rw [id_comp] at bz
        rw [bz,zero_comp]
    rw [hb] at eq
    have : Epi q := by unfold q; infer_instance
    have xz : x = 0 := (cancel_epi q).mp (by rw [eq, comp_zero])
    exact id_nonzero S ((cancel_mono x).mp (by simp [xz]))
  let := Abelian.epi_of_cokernel_π_eq_zero i (z.eq_zero_of_tgt _)
  let := isIso_of_mono_of_epi i
  exact v.iso (asIso i)

end CatLib.FusionCenter.Integrals
