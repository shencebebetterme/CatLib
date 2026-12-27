/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Homological.ExtSquare
public import CatLib.CategoryTheory.Homological.YonedaAlgebra
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # Graded interchange for extensions in a monoidal abelian category

Dimension shifting reduces both variables to a pair of short exact
sequences. The sign in degree one is that of the outer square.
No braiding, rigidity or finiteness assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.YonedaAlgebra
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [Abelian C] [HasExt C]
    {k : Type*} [CommRing k] [Linear k C]

/-- Two squares of classes anticommuting up to scalars compose to one. -/
private theorem comp_square {A B B' D E E' : C} {i : ℕ} {d : Ext A B 1} {b : Ext B D i} {e : Ext D E 1}
    {f : Ext B B' 1} {b' : Ext B' E i} {g : Ext A E' 1} {d' : Ext E' B' 1} {r : k}
    (hb : b.comp e rfl = r • f.comp b' (add_comm 1 i))
    (hd : d.comp f (rfl : 1 + 1 = 2) = -g.comp d' (rfl : 1 + 1 = 2)) :
    (d.comp b (add_comm 1 i)).comp e rfl =
      (-r) • g.comp (d'.comp b' (add_comm 1 i)) (add_comm 1 (i + 1)) := by
  rw [Ext.comp_assoc (a₁ := 1) (a₂ := i) (a₃ := 1) (a₁₂ := i + 1) (a₂₃ := i + 1)
      (a := i + 1 + 1) _ _ _ (add_comm 1 i) rfl (by lia), hb, Ext.comp_smul,
    ← Ext.comp_assoc (a₁ := 1) (a₂ := 1) (a₃ := i) (a₁₂ := 2) (a₂₃ := i + 1)
      (a := i + 1 + 1) _ _ _ rfl (add_comm 1 i) (by lia), hd, Ext.neg_comp,
    Ext.comp_assoc (a₁ := 1) (a₂ := 1) (a₃ := i) (a₁₂ := 2) (a₂₃ := i + 1)
      (a := i + 1 + 1) _ _ _ rfl (add_comm 1 i) (by lia), smul_neg, neg_smul]

/-- An interchange transports along isomorphisms. -/
private theorem conj_square {A B A' B' : C} {i j : ℕ} (eA : A' ≅ A) (eB : B' ≅ B) {d : Ext A B j}
    {d' : Ext A' B' j} {p : Ext A' A' i} {q : Ext B' B' i} {r : k}
    (hd : d'.comp (Ext.mk₀ eB.hom) (add_zero j) = (Ext.mk₀ eA.hom).comp d (zero_add j))
    (h : p.comp d' rfl = r • d'.comp q (add_comm j i)) :
    ((Ext.mk₀ eA.inv).comp (p.comp (Ext.mk₀ eA.hom) (add_zero i)) (zero_add i)).comp d rfl =
      r • d.comp ((Ext.mk₀ eB.inv).comp (q.comp (Ext.mk₀ eB.hom) (add_zero i)) (zero_add i))
        (add_comm j i) := by
  have h₂ : (Ext.mk₀ eA.inv).comp d' (zero_add j) = d.comp (Ext.mk₀ eB.inv) (add_zero j) :=
    calc (Ext.mk₀ eA.inv).comp d' (zero_add j)
        = ((Ext.mk₀ eA.inv).comp (d'.comp (Ext.mk₀ eB.hom) (add_zero j)) (zero_add j)).comp
            (Ext.mk₀ eB.inv) (add_zero j) := by
          rw [Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀,
            Iso.hom_inv_id, Ext.comp_mk₀_id]
      _ = _ := by rw [hd, Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
  rw [Ext.comp_assoc (a₁ := 0) (a₂ := i) (a₃ := j) (a₁₂ := i) (a₂₃ := i + j) (a := i + j)
      _ _ _ (zero_add i) rfl (by lia),
    Ext.comp_assoc_of_second_deg_zero, ← hd, ← Ext.comp_assoc_of_third_deg_zero, h,
    Ext.smul_comp, Ext.comp_smul, Ext.comp_assoc_of_third_deg_zero,
    ← Ext.comp_assoc (a₁ := 0) (a₂ := j) (a₃ := i) (a₁₂ := j) (a₂₃ := i + j) (a := i + j)
      _ _ _ (zero_add j) (add_comm j i) (by lia), h₂, Ext.comp_assoc_of_second_deg_zero]

variable [EnoughProjectives C]

/-- Induction by precomposing with the boundary of a short exact sequence. -/
@[elab_as_elim]
theorem induction_ext {Y : C} {motive : ∀ (n : ℕ) (X : C), Ext X Y n → Prop}
    (n : ℕ) (X : C) (a : Ext X Y n)
    (zero : ∀ {X} (f : X ⟶ Y), motive 0 X (Ext.mk₀ f))
    (step : ∀ {n} {S : ShortComplex C} (h : S.ShortExact) (b : Ext S.X₁ Y n),
      motive n S.X₁ b → motive (n+1) S.X₃ (h.extClass.comp b (add_comm 1 n))) :
    motive n X a := by
  induction n generalizing X with
  | zero =>
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).surjective a
    exact zero f
  | succ n ih =>
    let g := Projective.π X
    have h : (ShortComplex.mk _ _ (kernel.condition g)).ShortExact :=
      { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g) }
    obtain ⟨b,rfl⟩ := Ext.contravariant_sequence_exact₃ h Y a
      (((Ext.mk₀ g).comp a (zero_add _)).eq_zero_of_projective) (add_comm 1 n)
    exact step h b (ih _ b)

variable (k) [MonoidalCategory C] [MonoidalPreadditive C]
    [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteLimits (tensorRight X)]
    [∀ X : C, PreservesFiniteColimits (tensorRight X)]

private theorem boundary {S : ShortComplex C} (s : S.ShortExact)
    {i : ℕ} {X Y : C} (a : Ext X Y i) :
    (a.mapExactFunctor (tensorRight S.X₃)).comp
        (s.map_of_exact (tensorLeft Y)).extClass rfl =
      (-1 : k) ^ i • (s.map_of_exact (tensorLeft X)).extClass.comp
        (a.mapExactFunctor (tensorRight S.X₁)) (add_comm 1 i) := by
  induction i, X, a using induction_ext with
  | zero f =>
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, pow_zero, one_smul]
    exact (ShortComplex.ShortExact.extClass_naturality
      (s.map_of_exact (tensorLeft _)) (s.map_of_exact (tensorLeft Y))
      (S.mapNatTrans ((tensoringLeft C).map f))).symm
  | @step i T t b ih =>
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, pow_succ, mul_neg, mul_one]
    apply comp_square ih
    rw [Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    exact extClass_comp_extClass_eq_neg
      (S.mapNatTrans ((tensoringLeft C).map T.f)) (S.mapNatTrans ((tensoringLeft C).map T.g))
      (s.map_of_exact (tensorLeft T.X₁)) (s.map_of_exact (tensorLeft T.X₂))
      (s.map_of_exact (tensorLeft T.X₃))
      (T.map (tensorRight S.X₁)).zero (T.map (tensorRight S.X₂)).zero (T.map (tensorRight S.X₃)).zero
      (t.map_of_exact (tensorRight S.X₁)) (t.map_of_exact (tensorRight S.X₃))

/-- Tensoring two extension classes in opposite orders gives the Koszul sign. -/
theorem interchange {i j : ℕ} {X Y M N : C} (a : Ext X Y i) (v : Ext M N j) :
    (a.mapExactFunctor (tensorRight M)).comp (v.mapExactFunctor (tensorLeft Y)) rfl =
      (-1 : k) ^ (i * j) • (v.mapExactFunctor (tensorLeft X)).comp
        (a.mapExactFunctor (tensorRight N)) (add_comm j i) := by
  induction j, M, v using induction_ext with
  | zero g =>
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, mul_zero, pow_zero, one_smul]
    exact a.mapExactFunctor_comp_mk₀_natTransApp ((tensoringRight C).map g)
  | @step j S s b ih =>
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass,
      Ext.mapExactFunctor_extClass,
      ← Ext.comp_assoc (a₁ := i) (a₂ := 1) (a₃ := j) (a₁₂ := i + 1) (a₂₃ := j + 1)
        (a := i + (j + 1)) _ _ _ rfl (add_comm 1 j) (by omega), boundary k s a, Ext.smul_comp,
      Ext.comp_assoc (a₁ := 1) (a₂ := i) (a₃ := j) (a₁₂ := i + 1) (a₂₃ := i + j)
        (a := i + (j + 1)) _ _ _ (add_comm 1 i) rfl (by omega), ih, Ext.comp_smul, smul_smul,
      ← pow_add, ← Ext.comp_assoc (a₁ := 1) (a₂ := j) (a₃ := i) (a₁₂ := j + 1)
        (a₂₃ := i + j) (a := i + (j + 1)) _ _ _ (add_comm 1 j) (add_comm j i) (by omega),
      Nat.mul_succ, add_comm i (i * j)]

variable [MonoidalLinear k C]

/-- Tensor a self-extension of the unit with an object on the right. -/
def action (M : C) : YonedaAlgebra (𝟙_ C) →ₐ[k] YonedaAlgebra M :=
  mapTo k (tensorRight M) (λ_ M)

theorem action_comp {i j : ℕ} {M N : C} (a : Ext (𝟙_ C) (𝟙_ C) i) (v : Ext M N j) :
    (mapComponent k (tensorRight M) (λ_ M) i a).comp v rfl =
      (-1 : k) ^ (i * j) • v.comp (mapComponent k (tensorRight N) (λ_ N) i a) (add_comm j i) := by
  have h := v.mapExactFunctor_comp_mk₀_natTransApp (leftUnitorNatIso C).hom
  rw [Ext.id_mapExactFunctor] at h
  exact conj_square (λ_ M) (λ_ N) h (interchange k a v)

/-- The tensor action lies in the graded center of the Yoneda algebra. -/
theorem action_mul_of (M : C) {i j : ℕ}
    (a : Ext (𝟙_ C) (𝟙_ C) i) (v : Ext M M j) :
    action k M (of i a) * of j v =
      (-1 : k) ^ (i * j) • (of j v * action k M (of i a)) := by
  have congr {n n' : ℕ} (f : Ext M M i) (h : i + j = n) (h' : i + j = n') :
      of n (f.comp v h) = of n' (f.comp v h') := by subst h; subst h'; rfl
  rw [action, mapTo_of, ← mapComponent_apply k (tensorRight M) (λ_ M) i a, of_mul_of, of_mul_of,
    congr _ (add_comm i j) rfl, action_comp, of_smul, smul_smul,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- The graded Yoneda algebra of the tensor unit is graded commutative. -/
theorem graded_commutative {i j : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i) (b : Ext (𝟙_ C) (𝟙_ C) j) :
    of i a * of j b = (-1 : k) ^ (i * j) • (of j b * of i a) := by
  have h := a.mapExactFunctor_comp_mk₀_natTransApp (rightUnitorNatIso C).hom
  rw [Ext.id_mapExactFunctor] at h
  have e : action k (𝟙_ C) (of i a) = of i a := by
    rw [action, mapTo_of, show λ_ (𝟙_ C) = ρ_ (𝟙_ C) from Iso.ext unitors_equal]
    change of i ((Ext.mk₀ (ρ_ (𝟙_ C)).inv).comp
      ((a.mapExactFunctor (tensorUnitRight C)).comp (Ext.mk₀ ((rightUnitorNatIso C).hom.app _)) _) _) = _
    rw [h, Ext.mk₀_comp_mk₀_assoc]
    simp
  exact e ▸ action_mul_of k (𝟙_ C) a b

end CatLib.YonedaAlgebra
