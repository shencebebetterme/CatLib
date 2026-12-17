/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.Center.Trace
public import CatLib.TensorCategory.Pivotal.DualTrace

/-! # Additivity of the second indicator

The pivotal transpose exchanges the two indices of a matrix of forms on
a finite direct sum. Its diagonal blocks recover the transposes on the
summands, and its off-diagonal blocks contribute zero to the trace.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CatLib CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- Additivity of the categorical Frobenius–Schur indicator under finite
direct sums, with an arbitrary displayed decomposition. -/
theorem secondIndicator_decomposition (p : PivotalStructure C) {X : C}
    {n : ℕ} {B : Fin n → C} (e : X ≅ ⨁ B) :
    secondIndicator p X = ∑ i, secondIndicator p (B i) := by
  classical
  let ι i := biproduct.ι B i ≫ e.inv
  let π i := e.hom ≫ biproduct.π B i
  have total : ∑ i, π i ≫ ι i = 𝟙 X := by
    simp only [π, ι, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π B _)]; rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have total' : ∑ i, (ι i)ᘁ ≫ (π i)ᘁ = 𝟙 (Xᘁ : C) := by
    simp_rw [← comp_rightAdjointMate, ← FusionCenter.rightMate_sum, total, rightAdjointMate_id]
  have diag (i : Fin n) : ι i ≫ π i = 𝟙 (B i) := by simp [ι, π]
  have off (i j : Fin n) (ne : i ≠ j) : ι i ≫ π j = 0 := by simp [ι, π, biproduct.ι_π_ne _ ne]
  let get (i j : Fin n) : (X ⟶ (Xᘁ : C)) →ₗ[ℂ] (B i ⟶ ((B j)ᘁ : C)) :=
    (Linear.rightComp ℂ _ ((ι j)ᘁ)).comp (Linear.leftComp ℂ _ (ι i))
  let put (i j : Fin n) : (B i ⟶ ((B j)ᘁ : C)) →ₗ[ℂ] (X ⟶ (Xᘁ : C)) :=
    (Linear.rightComp ℂ _ ((π j)ᘁ)).comp (Linear.leftComp ℂ _ (π i))
  have blocks : ∑ i, ∑ j, (put i j).comp (get i j) = LinearMap.id := by
    ext f
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.id_apply]
    change ∑ i, ∑ j, (π i ≫ ((ι i ≫ f) ≫ (ι j)ᘁ)) ≫ (π j)ᘁ = f
    simp only [Category.assoc, ← Preadditive.comp_sum, total', Category.comp_id]
    simp_rw [← Category.assoc, ← Preadditive.sum_comp, total, Category.id_comp]
  let T := pivotalTranspose p X
  have restrict (i j : Fin n) (g : B i ⟶ ((B j)ᘁ : C)) :
      (get i j) (T ((put i j) g)) = p.iso.hom.app (B i) ≫ (doubleDual C).map (ι i ≫ π j) ≫
        gᘁ ≫ (ι j ≫ π i)ᘁ := by
    change (ι i ≫ (p.iso.hom.app X ≫ ((π i ≫ g) ≫ (π j)ᘁ)ᘁ)) ≫ (ι j)ᘁ = _
    have hn : ι i ≫ p.iso.hom.app X = p.iso.hom.app (B i) ≫ (doubleDual C).map (ι i) := p.iso.hom.naturality _
    rw [← Category.assoc (ι i), hn, Functor.map_comp (doubleDual C) (ι i) (π j)]
    simp only [comp_rightAdjointMate, Category.assoc]
    rfl
  have tb (i j : Fin n) :
      LinearMap.trace ℂ _ ((get i j).comp (T.comp (put i j))) =
        if i = j then secondIndicator p (B i) else 0 := by
    split_ifs with eq
    · subst j
      apply congrArg (LinearMap.trace ℂ _)
      ext g
      simpa [diag, pivotalTranspose] using restrict i i g
    · have hz : (get i j).comp (T.comp (put i j)) = 0 := by
        ext g
        simpa [off i j eq, off j i (Ne.symm eq), rightAdjointMate] using restrict i j g
      rw [hz, map_zero]
  change LinearMap.trace ℂ _ T = _
  calc
    _ = LinearMap.trace ℂ _ (T.comp (∑ i, ∑ j, (put i j).comp (get i j))) := by rw [blocks, LinearMap.comp_id]
    _ = ∑ i, ∑ j, LinearMap.trace ℂ _ ((get i j).comp (T.comp (put i j))) := by
      have e : T.comp (∑ i, ∑ j, (put i j).comp (get i j)) =
          ∑ i, ∑ j, (T.comp (put i j)).comp (get i j) := by ext; simp
      rw [e]
      simp only [map_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        LinearMap.trace_comp_comm' (get i j) (T.comp (put i j))
    _ = _ := by simp [tb]

section Center

variable [Fintype (SimpleClass C)] [RigidCategory (Center C)] [IsFusionCategory ℂ (Center C)]

/-- The trace of every power of the twist on the induced object is
additive in the inducing object. -/
theorem inductionTwistTrace_decomposition (r : RibbonStructure (Center C)) (s : ℕ) {X : C}
    {n : ℕ} {B : Fin n → C} (e : X ≅ ⨁ B) :
    let I := (inductionAdjunction (C := C) ℂ).1
    let tr := fun Y : C => ribbonTrace ℂ r (I.obj Y) (End.of (r.θ.hom.app (I.obj Y)) ^ s).asHom
    tr X = ∑ j, tr (B j) := by
  intro I tr
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  let adj := (inductionAdjunction (C := C) ℂ).2
  let F := Center.forget C
  have mult (b : SimpleClass (Center C)) :
      Module.finrank ℂ (b.rep ⟶ I.obj X) = ∑ j, Module.finrank ℂ (b.rep ⟶ I.obj (B j)) := by
    have dims (Y : C) : Module.finrank ℂ (b.rep ⟶ I.obj Y) = Module.finrank ℂ (F.obj b.rep ⟶ Y) :=
      (adjointHomLinearEquiv ℂ adj b.rep Y).finrank_eq
    simp_rw [dims]
    exact ((Linear.homCongr ℂ (Iso.refl (F.obj b.rep)) e).trans
      (homBiproductLinearEquiv ℂ (F.obj b.rep) B)).finrank_eq.trans (Module.finrank_pi_fintype ℂ)
  dsimp only [tr]
  simp_rw [ribbonTrace_twist_pow ℂ r, mult, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- A squared-twist indicator identity on simples extends to every object
of the same spherical fusion category. -/
theorem induction_secondIndicator_of_simples (p : PivotalStructure C) (r : RibbonStructure (Center C))
    (d : ℂ) (hs : ∀ i : SimpleClass C, ribbonTrace ℂ r (centralInductionObj ℂ i.rep)
      (End.of (r.θ.hom.app (centralInductionObj ℂ i.rep)) ^ 2).asHom = d * secondIndicator p i.rep)
    (X : C) :
    ribbonTrace ℂ r (centralInductionObj ℂ X) (End.of (r.θ.hom.app (centralInductionObj ℂ X)) ^ 2).asHom =
      d * secondIndicator p X := by
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition ℂ X
  rw [secondIndicator_decomposition p e, Finset.mul_sum]
  exact (inductionTwistTrace_decomposition r 2 e).trans (Finset.sum_congr rfl fun j _ => hs (v j))

end Center
end CatLib
