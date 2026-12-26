/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:46:20 +08:00
-/
module

public import CatLib.CategoryTheory.Dagger.Torsion
public import CatLib.TensorCategory.Unitary.CoisometricTensorator
public import CatLib.FusionCategory.Finiteness.Transformations

/-! # Monoidal comparisons between unitary tensor functors -/

@[expose] public section
noncomputable section
namespace CatLib.Unitary
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D]
  [UnitaryFusionCategory C] [UnitaryFusionCategory D]

/-- A dagger functor with unitary structure maps. -/
structure IsUnitary {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] [DaggerCategory C] [DaggerCategory D] (F : C ⥤ D) [F.Monoidal] : Prop where
  map : PreservesDagger F
  unit : dagger (ε F) = η F
  tensor (X Y : C) : dagger (μ F X Y) = δ F X Y

/-- Unitary tensor functors compose without any finiteness assumptions. -/
theorem IsUnitary.comp {A B E : Type*} [Category* A] [Category* B] [Category* E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E]
    [DaggerCategory A] [DaggerCategory B] [DaggerCategory E]
    {F : A ⥤ B} {G : B ⥤ E} [F.Monoidal] [G.Monoidal]
    (f : IsUnitary F) (g : IsUnitary G) : IsUnitary (F ⋙ G) := by
  refine ⟨fun u => by simp only [Functor.comp_map, f.map, g.map], ?_, ?_⟩
  · rw [comp_ε, comp_η, DaggerCategory.dagger_comp, g.unit, ← g.map, f.unit]
  · intro X Y
    rw [comp_μ, comp_δ, DaggerCategory.dagger_comp, g.tensor, ← g.map, f.tensor]

variable {F G : C ⥤ D} [F.Monoidal] [G.Monoidal] (u : IsUnitary F) (v : IsUnitary G)

/-- The pointwise adjoint is natural for dagger functors. -/
def adjoint (u : IsUnitary F) (v : IsUnitary G) (a : F ⟶ G) : G ⟶ F where
  app X := dagger (a.app X)
  naturality X Y f := by
    have e := congrArg dagger (a.naturality (dagger f))
    rw [u.map, v.map] at e
    simpa using e.symm

instance adjoint_monoidal (a : F ⟶ G) [a.IsMonoidal] :
    (adjoint u v a).IsMonoidal where
  unit := by
    have e := congrArg dagger (NatTrans.IsMonoidal.unit (τ := a))
    rw [DaggerCategory.dagger_comp, u.unit, v.unit] at e
    apply (cancel_mono (η F)).mp
    change (ε G ≫ dagger (a.app _)) ≫ _ = _
    simp only [Category.assoc, e, Functor.Monoidal.ε_η]
  tensor X Y := by
    have e := congrArg dagger (NatTrans.IsMonoidal.tensor (τ := a) X Y)
    rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp, u.tensor, v.tensor,
      UnitaryMonoidalCategory.tensor_dagger] at e
    apply (cancel_mono (δ F X Y)).mp
    dsimp [adjoint]
    simp only [Category.assoc, e, Functor.Monoidal.μ_δ, Functor.Monoidal.μ_δ_assoc,
      Category.comp_id]

variable [F.Additive] [F.Linear ℂ]

/-- A monoidal natural automorphism of a linear tensor functor has finite order. -/
theorem finite_order (a : Aut F) [a.asIso.hom.IsMonoidal] :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ X, End.of (a.asIso.hom.app X) ^ n = 1 := by
  let := finite_monoidalTransformations ℂ F F
  have hm (n : ℕ) : (a ^ n).asIso.hom.IsMonoidal := by
    induction n with
    | zero => exact inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))
    | succ n ih =>
      rw [pow_succ]
      exact inferInstanceAs (NatTrans.IsMonoidal (a.asIso.hom ≫ (a ^ n).asIso.hom))
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨(a ^ n).asIso.hom, hm n⟩ : {b : F ⟶ F // b.IsMonoidal}))
  have eq' : a ^ i = a ^ j := Aut.isoEquiv.injective <| Iso.ext (congrArg Subtype.val eq)
  obtain ⟨n,hn,h⟩ : ∃ n : ℕ, 0 < n ∧ a ^ n = 1 := by
    wlog lt : i < j generalizing i j
    · exact this j i ne.symm eq.symm eq'.symm (by omega)
    exact ⟨j - i, by omega, mul_left_cancel (a := a ^ i) (by rw [← pow_add, Nat.add_sub_of_le lt.le, mul_one, eq'])⟩
  refine ⟨n, hn.ne', fun X => ?_⟩
  have p (m : ℕ) : End.of (a.asIso.hom.app X) ^ m = End.of ((a ^ m).asIso.hom.app X) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ, pow_succ, ih]; rfl
  rw [p, h]
  rfl

include u v in
/-- Reutter, Theorem 2. No equivalence assumption on the two functors is needed. -/
theorem unitary_comparison (a : F ≅ G) [a.hom.IsMonoidal] (X : C) :
    IsUnitaryIso (a.app X) := by
  let b : G ≅ F := ⟨adjoint u v a.hom, adjoint v u a.inv,
    by ext Y; change dagger _ ≫ dagger _ = 𝟙 _; rw [← DaggerCategory.dagger_comp]; simp,
    by ext Y; change dagger _ ≫ dagger _ = 𝟙 _; rw [← DaggerCategory.dagger_comp]; simp⟩
  let : b.hom.IsMonoidal := adjoint_monoidal u v a.hom
  let : (Aut.of (a ≪≫ b)).asIso.hom.IsMonoidal := inferInstanceAs (NatTrans.IsMonoidal (a.hom ≫ b.hom))
  obtain ⟨n, hn, h⟩ := finite_order (Aut.of (a ≪≫ b))
  exact CStarCategory.unitary_of_pow (a.app X) hn (h X)

end CatLib.Unitary
