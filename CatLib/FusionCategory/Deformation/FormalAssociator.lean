/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:50:32 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FormalAssociatorObstruction

/-! # Formal rigidity of the associator from vanishing third cohomology

Fix the tensor bifunctor and let the associator vary through natural
isomorphisms over `C⟦t⟧`. With the unnormalized convention, the gauge is a
natural automorphism of the formal tensor bifunctor, reducing to the identity.
We impose the full associator equation, with no prescribed unit comparisons.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §§2 and 7.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.FormalAssociator
open CategoryTheory MonoidalCategory FormalSeries
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]

/-- A change of associator by a natural isomorphism of the binary tensor
bifunctor, reducing to the identity modulo `t`. -/
structure Gauge (x y : FormalAssociator C) where
  /-- A single natural isomorphism on the formal category, valid to all orders. -/
  iso : curriedTensor (FormalSeries C) ≅ curriedTensor (FormalSeries C)
  /-- The gauge acts as the identity at `t = 0`. -/
  reduces : ∀ X Y, coeff ((iso.hom.app X).app Y) 0 = 𝟙 (X.obj ⊗ Y.obj)
  /-- Associativity coherence for the identity functor equipped with this tensorator. -/
  intertwines : ∀ X Y Z,
    (iso.hom.app X).app Y ▷ Z ≫ (iso.hom.app (X ⊗ Y)).app Z ≫ (x.iso X Y Z).hom =
    (y.iso X Y Z).hom ≫ X ◁ (iso.hom.app Y).app Z ≫ (iso.hom.app X).app (Y ⊗ Z)

/-- The invertible series of two-cochains as a natural automorphism. -/
def tensorIso (a : ℕ → TwoCochain (𝟭 C)) (ha : a 0 = unitGauge C) :
    curriedTensor (FormalSeries C) ≅ curriedTensor (FormalSeries C) :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => gaugeIso a ha X Y) (by
    intro Y Z f
    simpa only [id_tensorHom] using! tensor_natural a (𝟙 X) f)) (by
    intro X Y f
    apply NatTrans.ext
    funext Z
    simpa only [tensorHom_id] using! tensor_natural a f (𝟙 Z))

@[simp] theorem tensorIso_app (a : ℕ → TwoCochain (𝟭 C)) (ha : a 0 = unitGauge C)
    (X Y : FormalSeries C) : ((tensorIso a ha).hom.app X).app Y = tensor a X Y := rfl

/-- Solving the coefficient equations gives an actual gauge to the constant associator. -/
def gaugeOfSolution (x : FormalAssociator C) (a : ℕ → TwoCochain (𝟭 C))
    (ha : a 0 = unitGauge C) (h : ∀ n, x.obstruction a n = 0) :
    Gauge x (trivial C) where
  iso := tensorIso a ha
  reduces := by
    intro X Y
    rw [tensorIso_app, coeff_tensorGauge, ha, unitGauge_atTensor]
  intertwines := by
    intro X Y Z
    have he : x.defect a X Y Z = 0 := by
      apply ext_hom
      intro n
      exact NatTrans.congr_app (NatTrans.congr_app
        (NatTrans.congr_app (h n) X.obj) Y.obj) Z.obj
    unfold defect AssociatorDefect.error TwoCochain.leftTree TwoCochain.rightTree at he
    rw [sub_eq_zero, Category.assoc] at he
    exact he

variable (k : Type*) [CommRing k] [Linear k C] [MonoidalLinear k C]

/-- Compatible correction in all orders, using `H³(C) = 0` to extend the
partial comparison at each successive degree. -/
theorem exists_gauge_series [Subsingleton (H3 C k)] (x : FormalAssociator C) :
    ∃ a : ℕ → TwoCochain (𝟭 C), a 0 = unitGauge C ∧ ∀ n, x.obstruction a n = 0 := by
  refine solve x.obstruction (unitGauge C) (x.obstruction_congr k)
    (x.obstruction_zero _ rfl) ?_
  intro a ha n hn
  have h : x.SolvesMod a (n+1) := fun i hi => hn i (Nat.le_of_lt_succ hi)
  obtain ⟨b, hb, hsol⟩ := (x.obstructionClass_eq_zero_iff k a ha (Nat.succ_pos n) h).mp
    (Subsingleton.elim _ _)
  exact ⟨b, fun i hi => hb i (Nat.lt_succ_of_le hi), hsol _ (Nat.lt_succ_self _)⟩

/-- Formal rigidity for the fixed tensor bifunctor. When `H³_DY(C) = 0`,
every associator satisfying the pentagon over `C⟦t⟧` and specializing to `α`
is related to `α` by a single natural tensorator specializing to the identity. -/
theorem rigidity_of_subsingleton_H3 [Subsingleton (H3 C k)] (x : FormalAssociator C) :
    Nonempty (Gauge x (trivial C)) := by
  obtain ⟨a, ha, h⟩ := x.exists_gauge_series k
  exact ⟨x.gaugeOfSolution a ha h⟩

end CatLib.DavydovYetter.FormalAssociator
