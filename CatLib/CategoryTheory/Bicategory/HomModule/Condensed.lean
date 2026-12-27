/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.EndSimple
public import CatLib.CategoryTheory.Bicategory.Presemisimple.ScalarEnd
public import CatLib.TensorCategory.Module.SeparabilitySection
/-
Every object of a finite semisimple 2-category is a retract of one object.
-/
public import CatLib.CategoryTheory.Bicategory.HomModule.Retract

@[expose] public section
/-!
# An object that all objects are retracts of

In a finite semisimple 2-category the direct sum `a` of representatives of the simple objects has
every object `b` as a retract: the identity 1-morphism of `b` is a retract of some `r ≫ l` with
`l : a ⟶ b` and `r : b ⟶ a`. The identity of `b` is a direct sum of simple 1-endomorphisms; each
of these is an idempotent, hence separable, monad, and splitting it gives a simple object.

* `CategoryTheory.Bicategory.IsFiniteSemisimpleTwoCategory.exists_forall_retract`: the statement.
-/

universe w w' v u

namespace CategoryTheory.Bicategory

open Limits

variable {B : Type u} [Bicategory.{w', v} B]

section Retract

variable {b : B} {p : b ⟶ b} {i : p ⟶ 𝟙 b} {q : 𝟙 b ⟶ p}

/-- The two multiplications of a retract of an identity 1-morphism agree. -/
theorem retractId_mul_eq (hiq : i ≫ q = 𝟙 p) :
    p ◁ i ≫ (ρ_ p).hom = i ▷ p ≫ (λ_ p).hom := by
  have : Mono i := mono_of_mono_fac hiq
  rw [← cancel_mono i]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, ← leftUnitor_naturality, whisker_exchange_assoc, unitors_equal]

/-- The multiplication of a retract of an identity 1-morphism is invertible. -/
theorem retractId_mul_hom_inv (hiq : i ≫ q = 𝟙 p) :
    (p ◁ i ≫ (ρ_ p).hom) ≫ ((ρ_ p).inv ≫ p ◁ q) = 𝟙 (p ≫ p) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← whiskerLeft_comp, hiq, whiskerLeft_id]

theorem retractId_mul_assoc_aux :
    (α_ p p p).inv ≫ (p ◁ i ≫ (ρ_ p).hom) ▷ p = p ◁ (i ▷ p ≫ (λ_ p).hom) := by
  bicategory

/-- A retract of an identity 1-morphism as an idempotent monad. -/
@[reducible]
def retractIdMonObj (hiq : i ≫ q = 𝟙 p) : MonObj p where
  one := q
  mul := p ◁ i ≫ (ρ_ p).hom
  one_mul := by
    change q ▷ p ≫ p ◁ i ≫ (ρ_ p).hom = (λ_ p).hom
    rw [retractId_mul_eq hiq, ← comp_whiskerRight_assoc]
    have : Mono i := mono_of_mono_fac hiq
    have h : (q ≫ i) ▷ p ≫ (λ_ p).hom ≫ i = (λ_ p).hom ≫ i := by
      rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
        rightUnitor_naturality, ← unitors_equal, ← Category.assoc ((𝟙 b) ◁ i),
        leftUnitor_naturality, Category.assoc]
      congr 1
      rw [← Category.assoc, hiq, Category.id_comp]
    exact (cancel_mono i).1 (by simpa only [Category.assoc] using h)
  mul_one := by
    change p ◁ q ≫ p ◁ i ≫ (ρ_ p).hom = (ρ_ p).hom
    rw [← whiskerLeft_comp_assoc]
    have : Mono i := mono_of_mono_fac hiq
    have h : p ◁ (q ≫ i) ≫ (ρ_ p).hom ≫ i = (ρ_ p).hom ≫ i := by
      rw [← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_equal,
        leftUnitor_naturality, unitors_equal, ← Category.assoc (i ▷ 𝟙 b),
        rightUnitor_naturality, Category.assoc]
      congr 1
      rw [← Category.assoc, hiq, Category.id_comp]
    exact (cancel_mono i).1 (by simpa only [Category.assoc] using h)
  mul_assoc := by
    change (p ◁ i ≫ (ρ_ p).hom) ▷ p ≫ p ◁ i ≫ (ρ_ p).hom =
      (α_ p p p).hom ≫ p ◁ (p ◁ i ≫ (ρ_ p).hom) ≫ p ◁ i ≫ (ρ_ p).hom
    rw [← Iso.inv_comp_eq, reassoc_of% (retractId_mul_assoc_aux (p := p) (i := i)),
      retractId_mul_eq hiq]

/-- A retract of an identity 1-morphism is a separable monad. -/
theorem isSeparableAlgebraObject_retractId (hiq : i ≫ q = 𝟙 p) :
    letI := retractIdMonObj hiq
    CatLib.IsSeparableAlgebraObject p := by
  let _ := retractIdMonObj hiq
  have h₁ := retractId_mul_hom_inv hiq
  have h₂ : ((ρ_ p).inv ≫ p ◁ q) ≫ (p ◁ i ≫ (ρ_ p).hom) = 𝟙 p := by
    rw [Category.assoc]
    erw [(retractIdMonObj hiq).mul_one]
    exact Iso.inv_hom_id _
  exact CatLib.IsSeparableAlgebraObject.of_mul_inverse ((ρ_ p).inv ≫ p ◁ q) h₁ h₂

end Retract

/-- The counit of a splitting with a section of an idempotent monad is invertible. -/
theorem isIso_counit_of_mono_mul {b c : B} {p : b ⟶ b} [MonObj p] [Mono (monadMul p)] {l : b ⟶ c}
    {r : c ⟶ b} (S : MonadSplitting p l r) [IsSplitEpi S.adj.counit] : IsIso S.adj.counit := by
  have hs : section_ S.adj.counit ≫ S.adj.counit = 𝟙 _ := IsSplitEpi.id _
  have hmono : Mono (l ◁ (S.adj.counit ▷ r)) := by
    rw [show l ◁ (S.adj.counit ▷ r) = l ◁ (α_ r l r).hom ≫ (α_ l r (l ≫ r)).inv ≫
      (S.ψ.hom ▷ (l ≫ r) ≫ p ◁ S.ψ.hom ≫ monadMul p) ≫ S.ψ.inv ≫ l ◁ (λ_ r).inv by
        rw [← S.mul_ψ]; simp]
    infer_instance
  let D : CatLib.TwoCategory.Condensation b c :=
    ⟨l, r, ⟨section_ S.adj.counit, S.adj.counit, hs⟩⟩
  refine ⟨section_ S.adj.counit, ?_, hs⟩
  apply D.whiskerRight_injective
  apply D.whiskerLeft_injective
  change l ◁ ((S.adj.counit ≫ section_ S.adj.counit) ▷ r) = l ◁ ((𝟙 _) ▷ r)
  rw [← cancel_mono (l ◁ (S.adj.counit ▷ r))]
  simp [← whiskerLeft_comp, ← comp_whiskerRight, hs]

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyFiniteLinear k B]

section Splitting

variable {b c : B} {l : b ⟶ c} {r : c ⟶ b} (s : 𝟙 c ⟶ r ≫ l) (ε : r ≫ l ⟶ 𝟙 c)
  (hsε : s ≫ ε = 𝟙 (𝟙 c)) {p : b ⟶ b} (ψ : l ≫ r ≅ p)

include k s ε hsε ψ in
/-- When the retracting composite is a simple 1-morphism with scalar endomorphisms only, the
retract is a simple object. -/
theorem simple_id_of_splitting (hc : Linear.IsFiniteSemisimple k (c ⟶ c)) (hp : ¬ IsZero p)
    (hp' : ∀ f : p ⟶ p, ∃ t : k, f = t • 𝟙 p) : Simple (𝟙 c) := by
  let Φ (θ : 𝟙 c ⟶ 𝟙 c) : p ⟶ p :=
    ψ.inv ≫ l ◁ ((λ_ r).inv ≫ θ ▷ r ≫ (λ_ r).hom) ≫ ψ.hom
  have hid : Φ (𝟙 _) = 𝟙 p := by simp [Φ]
  have hsmul (t : k) : Φ (t • 𝟙 _) = t • 𝟙 p := by
    rw [← hid]
    simp only [Φ, CatLib.TwoCategory.LocallyLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul]
  have hinj {θ θ' : 𝟙 c ⟶ 𝟙 c} (h : Φ θ = Φ θ') : θ = θ' := by
    simp only [Φ, cancel_epi, cancel_mono] at h
    let D : CatLib.TwoCategory.Condensation b c := ⟨l, r, ⟨s, ε, hsε⟩⟩
    have h₁ := D.whiskerLeft_injective h
    simp only [cancel_epi, cancel_mono] at h₁
    exact D.whiskerRight_injective h₁
  have hscal (θ : 𝟙 c ⟶ 𝟙 c) : ∃ t : k, θ = t • 𝟙 _ := by
    obtain ⟨t, ht⟩ := hp' (Φ θ)
    exact ⟨t, hinj (ht.trans (hsmul t).symm)⟩
  have hne : 𝟙 (𝟙 c) ≠ 0 := fun h0 => hp <| (IsZero.iff_id_eq_zero p).2 <| by
    rw [← hid, show 𝟙 (𝟙 c) = (0 : k) • 𝟙 (𝟙 c) by rw [zero_smul, h0], hsmul, zero_smul]
  have := hc.toIsSemisimpleCategory
  exact CatLib.HasSimpleBiproducts.simple_of_end_scalar k
    (fun hz => hne ((IsZero.iff_id_eq_zero _).mp hz)) hscal

end Splitting

namespace IsFiniteSemisimpleTwoCategory

variable (hB : IsFiniteSemisimpleTwoCategory B k)
include hB

/-- Finitely many objects are retracts of one object. -/
theorem exists_retract_family {n : ℕ} (s : Fin n → B) :
    ∃ a : B, ∀ i, ∃ (ι : s i ⟶ a) (ρ : a ⟶ s i), Nonempty (ι ≫ ρ ≅ 𝟙 (s i)) := by
  have := hB.hasFiniteDirectSums
  induction n with
  | zero =>
    obtain ⟨Z, -⟩ := HasFiniteDirectSums.exists_isZero (B := B)
    exact ⟨Z, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih fun i => s i.succ
    obtain ⟨D⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum (s 0) a
    refine ⟨D.pt, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact ⟨D.ι₁, D.π₁, ⟨D.ιπ₁⟩⟩
    | succ i =>
      obtain ⟨ι, ρ, ⟨e⟩⟩ := ha i
      exact ⟨ι ≫ D.ι₂, D.π₂ ≫ ρ, ⟨α_ ι D.ι₂ (D.π₂ ≫ ρ) ≪≫
        whiskerLeftIso ι ((α_ D.ι₂ D.π₂ ρ).symm ≪≫ whiskerRightIso D.ιπ₂ ρ ≪≫ λ_ ρ) ≪≫ e⟩⟩

/-- One object has every simple object as a retract. -/
theorem exists_forall_simple_retract :
    ∃ a : B, ∀ s : B, Simple (𝟙 s) →
      ∃ (ι : s ⟶ a) (ρ : a ⟶ s), Nonempty (ι ≫ ρ ≅ 𝟙 s) := by
  have := hB.finite_equivalenceClasses
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin
    (Quot fun X Y : {X : B // Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1))
  obtain ⟨a, ha⟩ := hB.exists_retract_family fun i => (e.symm i).out.1
  refine ⟨a, fun s hs => ?_⟩
  let P (X : {X : B // Simple (𝟙 X)}) : Prop :=
    ∃ (ι : X.1 ⟶ a) (ρ : a ⟶ X.1), Nonempty (ι ≫ ρ ≅ 𝟙 X.1)
  have key {X Y : B} (f : X ⟶ Y) (g : Y ⟶ X) (u : f ≫ g ≅ 𝟙 X) :
      (∃ (ι : Y ⟶ a) (ρ : a ⟶ Y), Nonempty (ι ≫ ρ ≅ 𝟙 Y)) →
        ∃ (ι : X ⟶ a) (ρ : a ⟶ X), Nonempty (ι ≫ ρ ≅ 𝟙 X) := by
    rintro ⟨ι, ρ, ⟨d⟩⟩
    exact ⟨f ≫ ι, ρ ≫ g, ⟨α_ f ι (ρ ≫ g) ≪≫
      whiskerLeftIso f ((α_ ι ρ g).symm ≪≫ whiskerRightIso d g ≪≫ λ_ g) ≪≫ u⟩⟩
  have hgen {X Y : {X : B // Simple (𝟙 X)}} (h : Relation.EqvGen
      (fun X Y : {X : B // Simple (𝟙 X)} => Nonempty (Bicategory.Equivalence X.1 Y.1)) X Y) :
      P X ↔ P Y := by
    induction h with
    | rel X Y h =>
      obtain ⟨d⟩ := h
      exact ⟨key d.inv d.hom d.counit, key d.hom d.inv d.unit.symm⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  let q := Quot.mk (fun X Y : {X : B // Simple (𝟙 X)} =>
    Nonempty (Bicategory.Equivalence X.1 Y.1)) ⟨s, hs⟩
  have hq : P q.out := by
    have := ha (e q)
    rwa [Equiv.symm_apply_apply] at this
  exact (hgen (Quot.eqvGen_exact (Quot.out_eq q))).1 hq

/-- A simple summand of an identity is split by an object with simple identity. -/
theorem exists_simple_split [IsAlgClosed k] {X : B} {p : X ⟶ X} [Simple p]
    (h : Retract p (𝟙 X)) :
    ∃ (c : B) (ι : c ⟶ X) (ρ : X ⟶ c), Simple (𝟙 c) ∧ Nonempty (ι ≫ ρ ≅ 𝟙 c) ∧
      Nonempty (ρ ≫ ι ≅ p) := by
  let _ := retractIdMonObj h.retract
  obtain ⟨⟨c, l, r, S, hS⟩⟩ :=
    hB.separableMonadsSplit X p (isSeparableAlgebraObject_retractId h.retract)
  have hc : Simple (𝟙 c) := simple_id_of_splitting hS.section_ S.adj.counit
    hS.id S.ψ (hB.isFiniteSemisimple c c) (Simple.not_isZero p)
    (hB.isFiniteSemisimple X X).end_eq_smul_id
  have : Mono (monadMul p) := mono_of_mono_fac (retractId_mul_hom_inv h.retract)
  have := IsSplitEpi.mk' hS
  have := isIso_counit_of_mono_mul S
  exact ⟨c, r, l, hc, ⟨asIso S.adj.counit⟩, ⟨S.ψ⟩⟩

/-- A simple summand of an identity 1-morphism factors through an object that has every simple
object as a retract. -/
theorem exists_factorization_of_simple [IsAlgClosed k] {a : B}
    (ha : ∀ s : B, Simple (𝟙 s) → ∃ (ι : s ⟶ a) (ρ : a ⟶ s), Nonempty (ι ≫ ρ ≅ 𝟙 s))
    {b : B} {p : b ⟶ b} [Simple p] {i : p ⟶ 𝟙 b} {q : 𝟙 b ⟶ p} (hiq : i ≫ q = 𝟙 p) :
    ∃ (r : b ⟶ a) (l : a ⟶ b), Nonempty (r ≫ l ≅ p) := by
  obtain ⟨c, r, l, hc, -, ⟨e⟩⟩ := hB.exists_simple_split (p := p) ⟨i, q, hiq⟩
  obtain ⟨ι, ρ, ⟨d⟩⟩ := ha c hc
  exact ⟨l ≫ ι, ρ ≫ r, ⟨α_ l ι (ρ ≫ r) ≪≫
    whiskerLeftIso l ((α_ ι ρ r).symm ≪≫ whiskerRightIso d r ≪≫ λ_ r) ≪≫ e⟩⟩

/-- One object of a finite semisimple 2-category has every object as a retract. -/
theorem exists_forall_retract [IsAlgClosed k] :
    ∃ a : B, ∀ b : B, ∃ (l : a ⟶ b) (r : b ⟶ a) (η : 𝟙 b ⟶ r ≫ l) (ε : r ≫ l ⟶ 𝟙 b),
      η ≫ ε = 𝟙 (𝟙 b) := by
  obtain ⟨a, ha⟩ := hB.exists_forall_simple_retract
  refine ⟨a, fun b => ?_⟩
  have := (hB.isFiniteSemisimple b b).1
  have := (hB.isFiniteSemisimple b a).1
  have := (hB.isFiniteSemisimple a b).1
  obtain ⟨n, S, d, hS, ⟨hd⟩, ⟨e₀⟩⟩ := CatLib.HasSimpleBiproducts.decompose (𝟙 b)
  let e := e₀.symm
  have hfac (j : Fin n) : ∃ (r : b ⟶ a) (l : a ⟶ b), Nonempty (r ≫ l ≅ S j) :=
    haveI := hS j
    hB.exists_factorization_of_simple ha (i := d.ι j ≫ e.hom) (q := e.inv ≫ d.π j)
      (by simp)
  choose r l f using hfac
  let η (j : Fin n) : 𝟙 b ⟶ (⨁ r) ≫ ⨁ l :=
    e.inv ≫ d.π j ≫ (f j).some.inv ≫ biproduct.ι r j ▷ l j ≫ (⨁ r) ◁ biproduct.ι l j
  let ε (j : Fin n) : (⨁ r) ≫ ⨁ l ⟶ 𝟙 b :=
    (⨁ r) ◁ biproduct.π l j ≫ biproduct.π r j ▷ l j ≫ (f j).some.hom ≫ d.ι j ≫ e.hom
  refine ⟨⨁ l, ⨁ r, ∑ j, η j, ∑ j, ε j, ?_⟩
  rw [Preadditive.sum_comp]
  have hzero {x y z : B} (g : x ⟶ y) (h h' : y ⟶ z) : g ◁ (0 : h ⟶ h') = 0 := by
    have := CatLib.TwoCategory.LocallyLinear.whiskerLeft_smul g (0 : k) (0 : h ⟶ h')
    rwa [zero_smul, zero_smul] at this
  have hne {i j : Fin n} (hij : i ≠ j) : η i ≫ ε j = 0 := by
    simp only [η, ε, Category.assoc]
    rw [← whiskerLeft_comp_assoc, biproduct.ι_π_ne _ hij, hzero, zero_comp, comp_zero,
      comp_zero, comp_zero, comp_zero]
  have hself (j : Fin n) : η j ≫ ε j = e.inv ≫ (d.π j ≫ d.ι j) ≫ e.hom := by
    simp only [η, ε, Category.assoc]
    rw [← whiskerLeft_comp_assoc, biproduct.ι_π_self, whiskerLeft_id, Category.id_comp,
      ← comp_whiskerRight_assoc, biproduct.ι_π_self, id_whiskerRight, Category.id_comp,
      Iso.inv_hom_id_assoc]
  rw [Finset.sum_congr rfl fun j _ => show η j ≫ ∑ i, ε i = e.inv ≫ (d.π j ≫ d.ι j) ≫ e.hom by
    rw [Preadditive.comp_sum, Finset.sum_eq_single j (fun i _ h => hne h.symm)
      fun h => absurd (Finset.mem_univ j) h, hself]]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hd]
  simp

end IsFiniteSemisimpleTwoCategory

end CategoryTheory.Bicategory
