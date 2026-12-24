/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:21:29 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.MonadBar

/-! # Isomorphisms of coefficients on the reduced monad bar complex
-/

@[expose] public section
noncomputable section
namespace CatLib.MonadBar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Preadditive C] {T : Monad C} [T.toFunctor.Additive]
  {M N M' N' : T.Algebra} (i : M ≅ M') (j : N ≅ N')

/-- Apply the monad n times to an isomorphism of the carriers. -/
def termIso : (n : ℕ) → term T M.A n ≅ term T M'.A n
  | 0 => T.forget.mapIso i
  | n+1 => T.toFunctor.mapIso (termIso n)

omit [T.toFunctor.Additive] in
theorem termIso_inv_tail (n : ℕ) :
    (termIso i (n+1)).inv ≫ tail T M n = tail T M' n ≫ (termIso i n).inv := by
  induction n with
  | zero => exact i.inv.h
  | succ n ih =>
    rw [tail_succ, tail_succ, Preadditive.comp_sub, Preadditive.sub_comp]
    apply congrArg₂ (· - ·)
    · exact T.μ.naturality (termIso i n).inv
    · change T.map (termIso i (n+1)).inv ≫ T.map _ = _ ≫ T.map (termIso i n).inv
      rw [← T.map_comp, ih, T.map_comp]

variable (k : Type*) [CommRing k] [Linear k C] [T.toFunctor.Linear k]

/-- Simultaneous change of the coefficients. -/
def cochainCongr (n : ℕ) :
    (term T M.A n ⟶ N.A) ≃ₗ[k] (term T M'.A n ⟶ N'.A) :=
  Linear.homCongr k (termIso i n) (T.forget.mapIso j)

omit [T.toFunctor.Additive] [T.toFunctor.Linear k] in
theorem cochainCongr_d (n : ℕ) (f : term T M.A n ⟶ N.A) :
    cochainCongr i j k (n+1) (differential T M N n f) =
      differential T M' N' n (cochainCongr i j k n f) := by
  change ((termIso i (n+1)).inv ≫ (T.map f ≫ N.a - tail T M n ≫ f)) ≫ j.hom.f =
    T.map (((termIso i n).inv ≫ f) ≫ j.hom.f) ≫ N'.a -
      tail T M' n ≫ ((termIso i n).inv ≫ f) ≫ j.hom.f
  rw [Preadditive.comp_sub, Preadditive.sub_comp, T.map_comp, T.map_comp, assoc _ (T.map j.hom.f) N'.a,
    j.hom.h, ← assoc _ (tail T M n), termIso_inv_tail]
  simp only [assoc]
  rfl

def complexCongr : complex T M N k ≅ complex T M' N' k :=
  HomologicalComplex.Hom.isoOfComponents (fun n => (cochainCongr i j k n).toModuleIso)
    (by
      intro n m h
      change n+1 = m at h
      subst m
      simp only [complex, CochainComplex.of_d]
      ext f : 2
      exact (cochainCongr_d i j k n f).symm)

end CatLib.MonadBar
