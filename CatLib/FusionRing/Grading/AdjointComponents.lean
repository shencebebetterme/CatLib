/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.FusionSupport

/-! # The adjoint subring and its indecomposable components (EGNO §3.6) -/

@[expose] public section
noncomputable section
open scoped Classical
namespace CatLib.BasedRingData
variable {ι A : Type*} [Ring A] (B : BasedRingData ι A)

private abbrev Ad := B.adjointSupport Set.univ

private theorem ad_generator (i : ι) {k : ι} (h : B.Occurs i (B.dual i) k) : k ∈ B.Ad :=
  Generated.of_mem ⟨i, Set.mem_univ _, h⟩

private theorem unit_index {u i : ι} (hu : B.basis u = 1) (h : B.basis.repr 1 i ≠ 0) : i = u := by
  by_contra e
  rw [← hu, Module.Basis.repr_self, Finsupp.single_eq_of_ne e] at h
  exact h rfl

private theorem dual_unit_index {u : ι} (hu : B.basis u = 1) : B.dual u = u := by
  apply B.basis.injective
  rw [← B.anti_basis, hu, map_one, MulOpposite.unop_one]

theorem occurs_unit_left {u : ι} (hu : B.basis u = 1) (i k : ι) :
    B.Occurs u i k ↔ i = k := by
  by_cases h : i = k <;> simp [PositiveBasis.Occurs, PositiveBasis.coeff, hu, h]

theorem occurs_unit_right {u : ι} (hu : B.basis u = 1) (i k : ι) :
    B.Occurs i u k ↔ i = k := by
  by_cases h : i = k <;> simp [PositiveBasis.Occurs, PositiveBasis.coeff, hu, h]

/-- The span of a subset of the basis is a left submodule over the adjoint
subring precisely when it contains every constituent of each such left product. -/
def AdjointLeftStable (S : Set ι) : Prop :=
  ∀ ⦃a x k⦄, a ∈ B.adjointSupport Set.univ → x ∈ S → B.Occurs a x k → k ∈ S

/-- Closure under the right action of the adjoint subring. -/
def AdjointRightStable (S : Set ι) : Prop :=
  ∀ ⦃a x k⦄, a ∈ B.adjointSupport Set.univ → x ∈ S → B.Occurs x a k → k ∈ S

private theorem right_of_left (hu : B.IsUnital) {S : Set ι} (left : B.AdjointLeftStable S) :
    B.AdjointRightStable S := by
  let P (a : ι) := ∀ ⦃x k⦄, x ∈ S → B.Occurs x a k → k ∈ S
  have gen (i g : ι) (hg : B.Occurs i (B.dual i) g) : P g := by
    intro x k hx hk
    obtain ⟨r, hr, hkr⟩ := (B.occurs_assoc x i (B.dual i) k).mpr ⟨g, hg, hk⟩
    have hri : B.Occurs (B.dual r) x (B.dual i) := by
      have q := B.coeff_cyclic i (B.dual r) x
      have t := B.coeff_cyclic x i (B.dual r)
      rw [B.dual_involutive] at t
      exact (not_congr (t.trans q).congr_left).mp hr
    obtain ⟨l, hl, hkl⟩ := (B.occurs_assoc r (B.dual r) x k).mpr ⟨B.dual i, hri, hkr⟩
    exact left (B.ad_generator r hl) hx hkl
  have mul {a b c} (pa : P a) (pb : P b) (hc : B.Occurs a b c) : P c := by
    intro x k hx hk
    obtain ⟨l, hl, e⟩ := (B.occurs_assoc x a b k).mpr ⟨c, hc, hk⟩
    exact pb (pa hx hl) e
  have stable (a : ι) (ha : a ∈ B.Ad) : P a ∧ P (B.dual a) := by
    induction ha with
    | @of_mem a ha =>
      obtain ⟨i, _, hi⟩ := ha
      have hd := (B.occurs_dual i (B.dual i) a).mpr hi
      rw [B.dual_involutive] at hd
      exact ⟨gen i a hi, gen i _ hd⟩
    | @unit a ha =>
      obtain ⟨u, hu⟩ := hu
      obtain rfl := B.unit_index hu ha
      rw [B.dual_unit_index hu]
      have p : P a := fun {_ _} hx hk => (B.occurs_unit_right hu _ _).mp hk ▸ hx
      exact ⟨p, p⟩
    | @dual a ha ih => simpa only [B.dual_involutive a] using And.intro ih.2 ih.1
    | @mul a b k ha hb hc ia ib =>
      exact ⟨mul ia.1 ib.1 hc, mul ib.2 ia.2 ((B.occurs_dual a b k).mpr hc)⟩
  exact fun {a _ _} ha hx hk => (stable a ha).1 hx hk

/-- EGNO 3.6.2. Left and right based submodules over the adjoint subring coincide,
including for unital based rings of infinite rank. -/
theorem adjointLeftStable_iff_rightStable (hu : B.IsUnital) (S : Set ι) :
    B.AdjointLeftStable S ↔ B.AdjointRightStable S := by
  refine ⟨B.right_of_left hu, fun hr => ?_⟩
  let T : Set ι := {i | B.dual i ∈ S}
  have tl : B.AdjointLeftStable T := fun {a x k} ha hx hk =>
    hr (Generated.dual ha) hx ((B.occurs_dual a x k).mpr hk)
  have tr := B.right_of_left hu tl
  intro a x k ha hx hk
  have hx' : B.dual x ∈ T := by change B.dual (B.dual x) ∈ S; rwa [B.dual_involutive]
  have e := tr (Generated.dual ha) hx' ((B.occurs_dual a x k).mpr hk)
  change B.dual (B.dual k) ∈ S at e
  rwa [B.dual_involutive] at e

/-- Two indices belong to the same component when multiplication by an adjoint
basis element can take the second to the first. -/
def SameAdjointComponent (x y : ι) : Prop := ∃ a ∈ B.adjointSupport Set.univ, B.Occurs a y x

private theorem ad_unit {u : ι} (hu : B.basis u = 1) : u ∈ B.Ad :=
  Generated.unit (by rw [← hu]; simp)

theorem component_refl (hu : B.IsUnital) (x : ι) : B.SameAdjointComponent x x := by
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, B.ad_unit hu, (B.occurs_unit_left hu x x).mpr rfl⟩

theorem component_symm {x y : ι} (h : B.SameAdjointComponent x y) : B.SameAdjointComponent y x := by
  obtain ⟨a, ha, hx⟩ := h
  exact ⟨B.dual a, Generated.dual ha, (B.occurs_left_dual a y x).mp hx⟩

theorem component_trans {x y z : ι} (hx : B.SameAdjointComponent x y)
    (hy : B.SameAdjointComponent y z) : B.SameAdjointComponent x z := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  obtain ⟨l, hl, eq⟩ := (B.occurs_assoc a b z x).mpr ⟨y, hy, hx⟩
  exact ⟨l, Generated.mul ha hb hl, eq⟩

private theorem component_left_stable (y : ι) : B.AdjointLeftStable {x | B.SameAdjointComponent x y} :=
  fun {_ _ _} ha hx hk => B.component_trans ⟨_, ha, hk⟩ hx

/-- The component containing a basis index is its smallest nonempty adjoint
sub-bimodule. Every stable subset containing any point contains the entire component. -/
theorem sameComponent_iff_stable_subsets (hu : B.IsUnital) (x y : ι) :
    B.SameAdjointComponent x y ↔ ∀ S : Set ι, B.AdjointLeftStable S → (x ∈ S ↔ y ∈ S) := by
  constructor
  · intro h S stable
    obtain ⟨a, ha, ea⟩ := h
    exact ⟨fun hx => stable (Generated.dual ha) hx ((B.occurs_left_dual a y x).mp ea), fun hy => stable ha hy ea⟩
  · intro hs
    exact (hs _ (B.component_left_stable y)).mpr (B.component_refl hu y)

private theorem right_component (hu : B.IsUnital) {x y : ι} (h : B.SameAdjointComponent x y) :
    ∃ a ∈ B.Ad, B.Occurs y a x := by
  let S : Set ι := {x | ∃ a ∈ B.Ad, B.Occurs y a x}
  have stable : B.AdjointRightStable S := by
    rintro a t k ha ⟨b, hb, ht⟩ hk
    obtain ⟨l, hl, e⟩ := (B.occurs_assoc y b a k).mp ⟨t, ht, hk⟩
    exact ⟨l, Generated.mul hb ha hl, e⟩
  obtain ⟨u, e⟩ := hu
  have mem : y ∈ S := ⟨u, B.ad_unit e, (B.occurs_unit_right e y y).mpr rfl⟩
  exact ((B.sameComponent_iff_stable_subsets ⟨u, e⟩ x y).mp h S
    ((B.adjointLeftStable_iff_rightStable ⟨u, e⟩ S).mpr stable)).mpr mem

/-- EGNO 3.6.3 in basis coordinates. If two indices are in the same adjoint
component then all constituents of the first times the dual of the second are adjoint. -/
theorem occurs_mul_dual_mem_adjoint {x y k : ι} (h : B.SameAdjointComponent x y)
    (hk : B.Occurs x (B.dual y) k) : k ∈ B.adjointSupport Set.univ := by
  obtain ⟨a, ha, hx⟩ := h
  obtain ⟨t, ht, e⟩ := (B.occurs_assoc a y (B.dual y) k).mp ⟨x, hx, hk⟩
  exact Generated.mul ha (B.ad_generator y ht) e

private theorem coord_zero_of_support {x : A} (L : A →ₗ[ℤ] ℤ)
    (h : ∀ i, B.basis.repr x i ≠ 0 → L (B.basis i) = 0) : L x = 0 := by
  rw [← B.basis.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun i hi => by rw [map_smul, h i (Finsupp.mem_support_iff.mp hi), smul_zero]

/-- EGNO 3.6.3 for arbitrary elements of one component, including signed
integral combinations and infinite-rank rings. -/
theorem mul_dual_supported_in_adjoint {c : ι} {x y : A}
    (hx : ∀ i, B.basis.repr x i ≠ 0 → B.SameAdjointComponent i c)
    (hy : ∀ j, B.basis.repr y j ≠ 0 → B.SameAdjointComponent j c)
    (k : ι) (hk : B.basis.repr (x * (B.anti y).unop) k ≠ 0) : k ∈ B.adjointSupport Set.univ := by
  by_contra hn
  apply hk
  let z := (B.anti y).unop
  apply B.coord_zero_of_support ((B.basis.coord k).comp (LinearMap.mulRight ℤ z))
  intro i hi
  apply B.coord_zero_of_support ((B.basis.coord k).comp (LinearMap.mulLeft ℤ (B.basis i)))
  intro j hj
  have ey := B.repr_anti y (B.dual j)
  rw [B.dual_involutive] at ey
  have comp := B.component_trans (hx i hi) (B.component_symm (hy _ (ey ▸ hj)))
  change B.coeff i j k = 0
  by_contra e
  apply hn
  exact B.occurs_mul_dual_mem_adjoint comp (by simpa only [B.dual_involutive j] using e)

theorem exists_product_index (hu : B.IsUnital) (a b : ι) : ∃ k, B.Occurs a b k := by
  by_contra! h
  apply B.basis_mul_ne_zero hu a b
  apply B.basis.repr.injective
  ext k
  simpa only [map_zero, Finsupp.zero_apply, PositiveBasis.coeff] using (h k : B.coeff a b k = 0)

theorem same_from_product (hu : B.IsUnital) {a b x y : ι} (hx : B.Occurs a b x) (hy : B.Occurs a b y) :
    B.SameAdjointComponent x y := by
  have e := (B.occurs_right_dual a b y).mp hy
  obtain ⟨t, ht, et⟩ := (B.occurs_assoc y (B.dual b) b x).mp ⟨a, e, hx⟩
  have ad := B.ad_generator (B.dual b) (by simpa only [B.dual_involutive b] using ht)
  exact ((B.adjointLeftStable_iff_rightStable hu _).mp (B.component_left_stable y))
    ad (B.component_refl hu y) et

/-- The component of a constituent of a product depends only on the two input
components. -/
theorem sameComponent_product (hu : B.IsUnital) {a b a' b' x y : ι}
    (ha : B.SameAdjointComponent a a') (hb : B.SameAdjointComponent b b')
    (hx : B.Occurs a b x) (hy : B.Occurs a' b' y) : B.SameAdjointComponent x y := by
  obtain ⟨l, hl, el⟩ := ha
  obtain ⟨z, hz, ez⟩ := (B.occurs_assoc l a' b x).mp ⟨a, el, hx⟩
  obtain ⟨r, hr, er⟩ := B.right_component hu hb
  obtain ⟨w, hw, ew⟩ := (B.occurs_assoc a' b' r z).mpr ⟨b, er, hz⟩
  have wy := B.same_from_product hu hw hy
  have zy := ((B.adjointLeftStable_iff_rightStable hu _).mp (B.component_left_stable y)) hr wy ew
  exact B.component_trans ⟨l, hl, ez⟩ zy

/-- The quotient set of indecomposable adjoint bimodule components. -/
def adjointComponentSetoid (hu : B.IsUnital) : Setoid ι where
  r := B.SameAdjointComponent
  iseqv := ⟨B.component_refl hu, B.component_symm, B.component_trans⟩

abbrev AdjointComponent (hu : B.IsUnital) := Quotient (B.adjointComponentSetoid hu)

/-- A choice of constituent used to compute the product in the component quotient. -/
def productIndex (hu : B.IsUnital) (i j : ι) := (B.exists_product_index hu i j).choose

theorem productIndex_spec (hu : B.IsUnital) (i j : ι) : B.Occurs i j (B.productIndex hu i j) :=
  (B.exists_product_index hu i j).choose_spec

theorem component_mul_assoc (hu : B.IsUnital) (a b c : ι) :
    B.SameAdjointComponent (B.productIndex hu (B.productIndex hu a b) c)
      (B.productIndex hu a (B.productIndex hu b c)) := by
  let k := B.productIndex hu (B.productIndex hu a b) c
  obtain ⟨z, hz, hk⟩ := (B.occurs_assoc a b c k).mp
    ⟨_, B.productIndex_spec hu a b, B.productIndex_spec hu _ c⟩
  exact B.sameComponent_product hu (B.component_refl hu _) (B.same_from_product hu hz (B.productIndex_spec hu b c))
    hk (B.productIndex_spec hu a _)

theorem component_dual {x y : ι} (hu : B.IsUnital) (h : B.SameAdjointComponent x y) :
    B.SameAdjointComponent (B.dual x) (B.dual y) := by
  obtain ⟨a, ha, e⟩ := B.right_component hu h
  exact ⟨_, Generated.dual ha, (B.occurs_dual y a x).mpr e⟩

/-- EGNO 3.6.4. The multiplication on indecomposable components is induced by
any constituent of a product. The component of the unit is the identity, and
duality induces inversion. -/
instance adjointComponentGroup (hu : B.IsUnital) : Group (B.AdjointComponent hu) where
  mul := Quotient.map₂ (B.productIndex hu) (fun _ _ ha _ _ hb =>
    B.sameComponent_product hu ha hb (B.productIndex_spec hu _ _) (B.productIndex_spec hu _ _))
  one := Quotient.mk _ hu.choose
  inv := Quotient.map B.dual (fun _ _ => B.component_dual hu)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => Quotient.sound (B.component_mul_assoc hu a b c)
  one_mul x := Quotient.inductionOn x fun a => congrArg (Quotient.mk (B.adjointComponentSetoid hu))
    ((B.occurs_unit_left hu.choose_spec a _).mp (B.productIndex_spec hu hu.choose a)).symm
  mul_one x := Quotient.inductionOn x fun a => congrArg (Quotient.mk (B.adjointComponentSetoid hu))
    ((B.occurs_unit_right hu.choose_spec a _).mp (B.productIndex_spec hu a hu.choose)).symm
  inv_mul_cancel x := Quotient.inductionOn x fun a => Quotient.sound (B.same_from_product hu
    (B.productIndex_spec hu (B.dual a) a) (by
      have e := B.coeff_dual_unit hu.choose_spec (B.dual a)
      rw [B.dual_involutive] at e
      exact e.trans_ne one_ne_zero))

/-- The canonical grading by indecomposable components. -/
def adjointComponentGrading (hu : B.IsUnital) : B.toPositiveBasis.Grading (B.AdjointComponent hu) where
  degree := Quotient.mk (B.adjointComponentSetoid hu)
  mul_degree a b _ h := Quotient.sound (B.same_from_product hu h (B.productIndex_spec hu a b))

theorem adjointComponentGrading_faithful (hu : B.IsUnital) : (B.adjointComponentGrading hu).IsFaithful :=
  Quotient.mk_surjective

theorem componentDegree_dual (hu : B.IsUnital) (i : ι) :
    (B.adjointComponentGrading hu).degree (B.dual i) = ((B.adjointComponentGrading hu).degree i)⁻¹ := rfl

theorem componentDegree_eq_one_iff (hu : B.IsUnital) (i : ι) :
    (B.adjointComponentGrading hu).degree i = 1 ↔ i ∈ B.adjointSupport Set.univ := by
  change Quotient.mk (B.adjointComponentSetoid hu) i = Quotient.mk _ hu.choose ↔ _
  constructor
  · intro eq
    obtain ⟨a, ha, e⟩ := Quotient.exact eq
    exact (B.occurs_unit_right hu.choose_spec a i).mp e ▸ ha
  · intro hi
    exact Quotient.sound ⟨i, hi, (B.occurs_unit_right hu.choose_spec i i).mpr rfl⟩

/-- Equation (3.6) characterizes the component product: all basis products
from the two fibers have all constituents in the specified fiber. -/
theorem component_mul_iff (hu : B.IsUnital) (a b c : B.AdjointComponent hu) :
    a * b = c ↔ ∀ i j k, (B.adjointComponentGrading hu).degree i = a →
      (B.adjointComponentGrading hu).degree j = b → B.Occurs i j k →
      (B.adjointComponentGrading hu).degree k = c := by
  let γ := B.adjointComponentGrading hu
  constructor
  · intro h i j k hi hj hk
    rw [γ.mul_degree i j k hk, hi, hj, h]
  · intro h
    obtain ⟨i, hi⟩ := B.adjointComponentGrading_faithful hu a
    obtain ⟨j, hj⟩ := B.adjointComponentGrading_faithful hu b
    obtain ⟨k, hk⟩ := B.exists_product_index hu i j
    rw [← hi, ← hj, ← γ.mul_degree i j k hk]
    exact h i j k hi hj hk

/-- An element belongs to the component if every nonzero basis coefficient has
the specified degree. -/
def InAdjointComponent (hu : B.IsUnital) (g : B.AdjointComponent hu) (x : A) : Prop :=
  ∀ i, B.basis.repr x i ≠ 0 → (B.adjointComponentGrading hu).degree i = g

private theorem basis_in_component (hu : B.IsUnital) (i : ι) :
    B.InAdjointComponent hu ((B.adjointComponentGrading hu).degree i) (B.basis i) := by
  intro k h
  by_contra e
  have n : k ≠ i := fun hi => e (by rw [hi])
  exact h (by rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne n])

/-- The multiplication criterion of equation (3.6) on all homogeneous elements
of the integral ring. -/
theorem component_mul_iff_homogeneous (hu : B.IsUnital) (a b c : B.AdjointComponent hu) :
    a * b = c ↔ ∀ x y : A, B.InAdjointComponent hu a x → B.InAdjointComponent hu b y →
      B.InAdjointComponent hu c (x * y) := by
  rw [B.component_mul_iff]
  constructor
  · intro rule x y hx hy k hk
    by_contra wrong
    apply hk
    apply B.coord_zero_of_support ((B.basis.coord k).comp (LinearMap.mulRight ℤ y))
    intro i hi
    apply B.coord_zero_of_support ((B.basis.coord k).comp (LinearMap.mulLeft ℤ (B.basis i)))
    intro j hj
    change B.coeff i j k = 0
    exact not_ne_iff.mp (fun h => wrong (rule i j k (hx i hi) (hy j hj) h))
  · intro rule i j k hi hj hk
    subst a
    subst b
    exact rule _ _ (B.basis_in_component hu i) (B.basis_in_component hu j) k hk

private theorem any_degree_unit {G : Type*} [Group G] (γ : B.toPositiveBasis.Grading G)
    {u : ι} (hu : B.basis u = 1) : γ.degree u = 1 := by
  have eq := γ.mul_degree u u u ((B.occurs_unit_left hu u u).mpr rfl)
  exact mul_left_cancel (show γ.degree u * γ.degree u = γ.degree u * 1 by simpa using eq.symm)

private theorem any_degree_dual {G : Type*} [Group G] (γ : B.toPositiveBasis.Grading G)
    (hu : B.IsUnital) (i : ι) : γ.degree (B.dual i) = (γ.degree i)⁻¹ := by
  obtain ⟨u, hu⟩ := hu
  have eq := γ.mul_degree i (B.dual i) u ((B.coeff_dual_unit hu i).trans_ne one_ne_zero)
  exact eq_inv_of_mul_eq_one_right (eq.symm.trans (B.any_degree_unit γ hu))

/-- Any grading is constant on the indecomposable adjoint components. -/
theorem degree_eq_of_sameComponent {G : Type*} [Group G] (γ : B.toPositiveBasis.Grading G)
    (hu : B.IsUnital) {x y : ι} (h : B.SameAdjointComponent x y) : γ.degree x = γ.degree y := by
  have neutral (a : ι) (ha : a ∈ B.Ad) : γ.degree a = 1 := by
    induction ha with
    | of_mem ha =>
      obtain ⟨i, _, hi⟩ := ha
      rw [γ.mul_degree _ _ _ hi, B.any_degree_dual γ hu, mul_inv_cancel]
    | unit ha => exact (B.unit_index hu.choose_spec ha) ▸ B.any_degree_unit γ hu.choose_spec
    | dual _ ih => rw [B.any_degree_dual γ hu, ih, inv_one]
    | mul _ _ hc ia ib => rw [γ.mul_degree _ _ _ hc, ia, ib, mul_one]
  obtain ⟨a, ha, e⟩ := h
  rw [γ.mul_degree a y x e, neutral a ha, one_mul]

/-- The component grading of 3.6.4 agrees with the presented universal grading
of 3.6.6: their degree maps have exactly the same fibers. -/
theorem universalDegree_eq_iff_sameComponent (hu : B.IsUnital) (x y : ι) :
    B.universalGrading.degree x = B.universalGrading.degree y ↔ B.SameAdjointComponent x y := by
  refine ⟨fun eq => ?_, B.degree_eq_of_sameComponent B.universalGrading hu⟩
  let γ := B.adjointComponentGrading hu
  apply Quotient.exact (s := B.adjointComponentSetoid hu)
  change γ.degree x = γ.degree y
  rw [← γ.lift_degree B.toPositiveBasis x, ← γ.lift_degree B.toPositiveBasis y, eq]

end CatLib.BasedRingData
