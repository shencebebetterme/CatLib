/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:56:08 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.MonadResolution

/-! # GHS Proposition 2.14 in the original face order

The first face uses the source action, the interior faces multiply
adjacent copies of the monad and the last one uses the target action.
In these coordinates the adjunction isomorphism has no extra sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonadBar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (T : Monad C) [T.toFunctor.Additive]
  (X Y : T.Algebra)

/-- The first `n+1` faces of (2.23), before composing with the cochain. -/
def initialFaces : (n : ℕ) → term T X.A (n+1) ⟶ term T X.A n
  | 0 => X.a
  | n+1 => T.map (initialFaces n) +
      (-1 : ℤ)^(n+1) • (show T.obj (term T X.A (n+1)) ⟶ T.obj (term T X.A n)
        from T.μ.app _)

theorem initialFaces_eq (n : ℕ) :
    initialFaces T X n = (-1 : ℤ)^n • tail T X n := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [initialFaces, ih, CategoryTheory.Functor.map_zsmul, tail_succ, smul_sub,
      pow_succ, mul_neg_one, neg_smul, neg_smul, sub_neg_eq_add]
    exact add_comm _ _

variable (k : Type*) [CommRing k] [Linear k C] [T.toFunctor.Linear k]

def nonhomogeneousD (n : ℕ) :=
  (-1 : ℤ)^(n+1) • linearDifferential T X Y k n

/-- The component formula (2.23). -/
theorem nonhomogeneousD_apply (n : ℕ) (f : term T X.A n ⟶ Y.A) :
    nonhomogeneousD T X Y k n f =
      initialFaces T X n ≫ f + (-1 : ℤ)^(n+1) • (T.map f ≫ Y.a) := by
  change (-1 : ℤ)^(n+1) • (T.map f ≫ Y.a - tail T X n ≫ f) = _
  rw [initialFaces_eq, Preadditive.zsmul_comp, smul_sub, pow_succ, mul_neg_one,
    neg_smul, neg_smul, sub_neg_eq_add]
  exact add_comm _ _

def nonhomogeneous : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k (term T X.A n ⟶ Y.A))
    (fun n => ModuleCat.ofHom (nonhomogeneousD T X Y k n)) (fun n => by
      ext f : 2
      change nonhomogeneousD T X Y k (n+1) (nonhomogeneousD T X Y k n f) = 0
      rw [nonhomogeneousD, nonhomogeneousD, LinearMap.smul_apply, LinearMap.smul_apply,
        map_zsmul, show linearDifferential T X Y k (n+1) (linearDifferential T X Y k n f) = 0
          from differential_sq _ _ _ _ _, smul_zero, smul_zero])

def nonhomogeneousIso : Bar.complex T.adj.counit X k Y ≅ nonhomogeneous T X Y k :=
  HomologicalComplex.Hom.isoOfComponents (fun i => (Bar.reduceCochain T.adj k X Y i).toModuleIso)
    (by
      intro i j h
      change i+1 = j at h
      subst j
      simp only [Bar.complex, Augmented.complex, nonhomogeneous, CochainComplex.of_d]
      ext f : 2
      refine Eq.trans ?_ (Bar.reduceCochain_d T.adj k X Y i f).symm
      unfold differential
      rw [Bar.return_action, Bar.return_tail]
      rfl)

end CatLib.MonadBar
