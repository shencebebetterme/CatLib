/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:46:13 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.FrameNumberField
public import CatLib.CategoryTheory.Semisimple.FrameCoordinates

/-! # Matrix calculus over a fixed intermediate field -/

@[expose] public section
noncomputable section
namespace CatLib.Semisimple
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [CharZero k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    (K : IntermediateField ℚ k) {i j l : SimpleClass C}

/-- A scalar morphism between simple representatives with coefficient in `K`. -/
def ScalarOver (f : i.rep ⟶ j.rep) : Prop :=
  f = 0 ∨ ∃ (e : i = j) (a : k), a ∈ K ∧ f = a • eqToHom (congrArg SimpleClass.rep e)

namespace ScalarOver

theorem zero (i j : SimpleClass C) : ScalarOver K (0 : i.rep ⟶ j.rep) := Or.inl rfl

theorem id (i : SimpleClass C) : ScalarOver K (𝟙 i.rep) :=
  Or.inr ⟨rfl, 1, one_mem _, by simp⟩

variable {K} {f : i.rep ⟶ j.rep}

theorem smul (h : ScalarOver K f) {a : k} (ha : a ∈ K) : ScalarOver K (a • f) := by
  rcases h with rfl | ⟨e,b,hb,rfl⟩
  · exact Or.inl (smul_zero _)
  · exact Or.inr ⟨e,a*b,mul_mem ha hb,(mul_smul _ _ _).symm⟩

theorem add (h : ScalarOver K f) {g : i.rep ⟶ j.rep} (u : ScalarOver K g) :
    ScalarOver K (f+g) := by
  rcases h with rfl | ⟨e,a,ha,rfl⟩
  · rwa [zero_add]
  rcases u with rfl | ⟨_,b,hb,rfl⟩
  · rw [add_zero]
    exact Or.inr ⟨e,a,ha,rfl⟩
  · exact Or.inr ⟨e,a+b,add_mem ha hb,(add_smul _ _ _).symm⟩

theorem sum {I : Type*} [Fintype I] (v : I → (i.rep ⟶ j.rep))
    (h : ∀ a, ScalarOver K (v a)) : ScalarOver K (∑ a, v a) :=
  Finset.sum_induction _ _ (fun _ _ x y => x.add y) (zero K i j) (fun a _ => h a)

theorem comp (h : ScalarOver K f) {g : j.rep ⟶ l.rep} (u : ScalarOver K g) :
    ScalarOver K (f ≫ g) := by
  rcases h with rfl | ⟨rfl,a,ha,rfl⟩
  · exact Or.inl zero_comp
  · simpa using u.smul ha

end ScalarOver

namespace AlgebraicFrame
variable {X Y Z : C} {A : AlgebraicFrame k X} {B : AlgebraicFrame k Y}
    {D : AlgebraicFrame k Z} {u v : X ⟶ Y}

theorem definedOver_zero (A : AlgebraicFrame k X) (B : AlgebraicFrame k Y) :
    A.DefinedOver B K 0 := fun _ _ => Or.inl (by simp)

theorem simple_id (i : SimpleClass C) : (simple k i).DefinedOver (simple k i) K (𝟙 _) := by
  intro _ _
  simpa [simple, ScalarOver] using ScalarOver.id K i

variable {K}

theorem DefinedOver.entry (h : A.DefinedOver B K u) (i : A.index) (j : B.index) :
    ScalarOver K (A.ι i ≫ u ≫ B.π j) := h i j

theorem DefinedOver.pairing (h : A.DefinedOver A K (𝟙 _)) (i j : A.index) :
    ScalarOver K (A.ι i ≫ A.π j) := by simpa using h.entry i j

theorem DefinedOver.projection (h : A.DefinedOver A K (𝟙 _)) (i : A.index) :
    A.DefinedOver (simple k (A.label i)) K (A.π i) := by
  intro j _
  simpa [simple, ScalarOver] using h.pairing j i

theorem DefinedOver.inclusion (h : A.DefinedOver A K (𝟙 _)) (i : A.index) :
    (simple k (A.label i)).DefinedOver A K (A.ι i) := by
  intro _ j
  simpa [simple, ScalarOver] using h.pairing i j

theorem DefinedOver.comp (hu : A.DefinedOver B K u) {w : Y ⟶ Z} (hv : B.DefinedOver D K w) :
    A.DefinedOver D K (u ≫ w) := by
  intro i j
  have h := ScalarOver.sum _ fun r => (hu.entry i r).comp (hv.entry r j)
  simp only [Category.assoc, ← Preadditive.comp_sum] at h
  simp_rw [← Category.assoc (B.π _) (B.ι _)] at h
  rw [← Preadditive.sum_comp, B.total, Category.id_comp] at h
  rw [Category.assoc u]
  exact h

theorem DefinedOver.add (hu : A.DefinedOver B K u) (hv : A.DefinedOver B K v) :
    A.DefinedOver B K (u+v) := by
  intro i j
  simpa only [ScalarOver, Preadditive.add_comp, Preadditive.comp_add] using
    (hu.entry i j).add (hv.entry i j)

theorem DefinedOver.smul (hu : A.DefinedOver B K u) {a : k} (ha : a ∈ K) :
    A.DefinedOver B K (a • u) := fun i j => by simpa [ScalarOver] using (hu.entry i j).smul ha

theorem definedOver_sum {I : Type*} [Fintype I] {w : I → (X ⟶ Y)}
    (hw : ∀ i, A.DefinedOver B K (w i)) : A.DefinedOver B K (∑ i, w i) := by
  intro i j
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  exact ScalarOver.sum _ fun r => (hw r).entry i j

/-- Inclusion of the matrix space over `K` spans all ambient morphisms. -/
theorem spanning_over [IsAlgClosed k] [LocallyFinite k C]
    (a : A.DefinedOver A K (𝟙 _)) (b : B.DefinedOver B K (𝟙 _)) :
    Spanning k (A.DefinedOver B K) := by
  intro U h f
  rw [← A.expand B f]
  refine U.sum_mem fun i _ => U.sum_mem fun j _ => ?_
  have factor {i j : SimpleClass C} (f : i.rep ⟶ j.rep) :
      ∃ r : k, ∃ v : i.rep ⟶ j.rep, ScalarOver K v ∧ f = r • v := by
    by_cases hz : f = 0
    · exact ⟨1,0,ScalarOver.zero K i j, by simp [hz]⟩
    let := isIso_of_hom_simple hz
    have e : i = j := by simpa using SimpleClass.of_eq_iff.mpr ⟨asIso f⟩
    subst j
    obtain ⟨r,hr⟩ := (split_of_isAlgClosed C k i.rep).2 (End.of f)
    exact ⟨r,_,ScalarOver.id K i, by simpa [Algebra.algebraMap_eq_smul_one] using congrArg End.asHom hr.symm⟩
  obtain ⟨r,v,hv,e⟩ := factor (A.ι i ≫ f ≫ B.π j)
  rw [e, Linear.smul_comp, Linear.comp_smul]
  apply U.smul_mem
  apply h
  intro m n
  simpa only [ScalarOver, Category.assoc] using ((a.pairing m i).comp hv).comp (b.pairing j n)

end AlgebraicFrame
end CatLib.Semisimple
