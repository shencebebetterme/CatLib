/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:05:15 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteComodule
public import CatLib.CategoryTheory.Abelian.Subquotients
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.Order

/-! # Coefficients and subquotients of finite comodules

If the matrix coefficients of `X` are contained in those of `Y`, then `X`
is a quotient of a subobject of finitely many copies of `Y`. This works
for left and right comodules, over an arbitrary field. No semisimplicity
assumption is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.finiteRational

open CategoryTheory Limits
open scoped ModuleCat Classical ZeroObject
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type w} [Field k] {C : Type v} [AddCommGroup C] [Module k C]
    {A : Type u} [Ring A] [Algebra k A] (e : A ≃ₗ[k] Module.Dual k C)
    (X Y : (finiteRational e).FullSubcategory)
local notation "P" => finiteRational e

/-- The space spanned by the matrix coefficients of the coaction. -/
def coefficientSpace : Submodule k C :=
  Submodule.span k {c | ∃ (x : X.obj) (φ : Module.Dual k X.obj), ∀ a : A, φ (a • x) = e a c}

/-- A functional annihilates a comodule precisely when it vanishes on
the coefficient space. -/
theorem annihilates_iff (a : A) :
    (∀ x : X.obj, a • x = 0) ↔ coefficientSpace e X ≤ LinearMap.ker (e a) := by
  constructor
  · intro h
    apply Submodule.span_le.mpr
    rintro c ⟨x, φ, hc⟩
    change e a c = 0
    rw [← hc, h, map_zero]
  · intro h x
    apply (Module.forall_dual_apply_eq_zero_iff k _).mp
    intro φ
    obtain ⟨c, hc⟩ := X.property.2 x φ
    rw [hc]
    exact h (Submodule.subset_span ⟨x, φ, hc⟩)

/-- Two maps from the same free module give a subquotient presentation
whenever the kernel of the first is contained in that of the second. -/
private theorem subquotient_of_maps {M : Type u} [AddCommGroup M] [Module A M]
    {n : ℕ} (f : M →ₗ[A] (Fin n → Y.obj)) (g : M →ₗ[A] X.obj)
    (h : LinearMap.ker f ≤ LinearMap.ker g) (hg : Function.Surjective g) :
    IsSubquotientOf X (⨁ fun _ : Fin n => Y) := by
  let W (_ : Fin n) := Y
  let U := ModuleCat.of A (M ⧸ LinearMap.ker f)
  let i : U ⟶ ModuleCat.of A (Fin n → Y.obj) :=
    ModuleCat.ofHom ((LinearMap.ker f).liftQ f le_rfl)
  let p : U ⟶ X.obj := ModuleCat.ofHom ((LinearMap.ker f).liftQ g h)
  have : Mono i := (ModuleCat.mono_iff_injective i).mpr
    (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ f le_rfl le_rfl))
  have : Epi p := by
    apply (ModuleCat.epi_iff_surjective p).mpr
    intro x
    obtain ⟨m, rfl⟩ := hg x
    exact ⟨Submodule.Quotient.mk m, rfl⟩
  let S : (P).FullSubcategory := ⟨U, (P).prop_of_mono (i ≫
    (ModuleCat.biproductIsoPi ((P).ι.obj ∘ W)).inv ≫ ((P).ι.mapBiproduct W).inv) (⨁ W).property⟩
  let j : S ⟶ ⨁ W := (P).homMk (i ≫
    (ModuleCat.biproductIsoPi ((P).ι.obj ∘ W)).inv ≫ ((P).ι.mapBiproduct W).inv)
  let q : S ⟶ X := (P).homMk p
  exact ⟨S, j, q, (P).ι.mono_of_mono_map (f := j) (by dsimp [j]; infer_instance),
    (P).ι.epi_of_epi_map (f := q) (by exact ‹Epi p›)⟩

/-- Take one copy of the regular action for each basis vector of `X`.
Its action on a basis of `Y` detects its action on all of `X`. Hence
`X` is a subquotient of at most `dim X * dim Y` copies of `Y`. -/
theorem subquotient_of_annihilator
    (h : ∀ a : A, (∀ y : Y.obj, a • y = 0) → ∀ x : X.obj, a • x = 0) :
    ∃ n : ℕ, IsSubquotientOf X (⨁ fun _ : Fin n => Y) := by
  let m := Module.finrank k X.obj
  let n := Module.finrank k Y.obj
  let b := Module.finBasis k X.obj
  let d := Module.finBasis k Y.obj
  let r : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let f : (Fin m → A) →ₗ[A] (Fin (m * n) → Y.obj) :=
    LinearMap.pi fun t => (LinearMap.toSpanSingleton A Y.obj (d (r.symm t).2)).comp
      (LinearMap.proj (r.symm t).1)
  let g : (Fin m → A) →ₗ[A] X.obj :=
    ∑ i : Fin m, (LinearMap.toSpanSingleton A X.obj (b i)).comp (LinearMap.proj i)
  have g_apply (a : Fin m → A) : g a = ∑ i : Fin m, a i • b i := by
    simp [g]
  refine ⟨m * n, subquotient_of_maps e X Y f g ?_ ?_⟩
  · intro a ha
    have hz (i : Fin m) (j : Fin n) : a i • d j = 0 := by
      have ht := congrFun (LinearMap.mem_ker.mp ha) (r (i, j))
      simpa [f] using ht
    rw [LinearMap.mem_ker, g_apply]
    refine Finset.sum_eq_zero fun i _ => h (a i) ?_ (b i)
    intro y
    rw [← d.sum_repr y, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [smul_comm (a i), hz, smul_zero]
  · intro x
    refine ⟨fun i => algebraMap k A (b.repr x i), ?_⟩
    rw [g_apply]
    simp only [IsScalarTower.algebraMap_smul]
    exact b.sum_repr x

/-- Inclusion of coefficient spaces implies generation by finite sums and
subquotients. The coefficient space need not be the entire coalgebra. -/
theorem subquotient_of_coefficients (h : coefficientSpace e X ≤ coefficientSpace e Y) :
    ∃ n : ℕ, IsSubquotientOf X (⨁ fun _ : Fin n => Y) := by
  apply subquotient_of_annihilator e X Y
  intro a ha
  exact (annihilates_iff e X a).mpr (h.trans ((annihilates_iff e Y a).mp ha))

/-- Passing to a subcomodule can only shrink the coefficient space. -/
theorem coefficientSpace_mono {X Y : (finiteRational e).FullSubcategory} (f : X ⟶ Y) [Mono f] :
    coefficientSpace e X ≤ coefficientSpace e Y := by
  have inj : Function.Injective (f.hom.hom.restrictScalars k) :=
    (ModuleCat.mono_iff_injective ((P).ι.map f)).mp inferInstance
  apply Submodule.span_le.mpr
  rintro c ⟨x, φ, hc⟩
  obtain ⟨ψ, rfl⟩ := LinearMap.dualMap_surjective_of_injective inj φ
  apply Submodule.subset_span
  refine ⟨f.hom.hom x, ψ, fun a => ?_⟩
  rw [← map_smul]
  exact hc a

section Dominance

variable {D : Type*} [Category* D] (F : D ⥤ (finiteRational e).FullSubcategory)

/-- Coefficients separating the dual algebra generate the whole coalgebra. -/
theorem iSup_coefficients_of_separates
    (h : ∀ a : A, (∀ Z : D, ∀ x : (F.obj Z).obj, a • x = 0) → a = 0) :
    (⨆ Z : D, coefficientSpace e (F.obj Z)) = ⊤ := by
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro l hl
  obtain ⟨a, rfl⟩ := e.surjective l
  have ha : a = 0 := by
    apply h
    intro Z
    apply (annihilates_iff e (F.obj Z) a).mpr
    intro c hc
    exact (Submodule.mem_dualAnnihilator (e a)).mp hl c
      (le_iSup (fun Z : D => coefficientSpace e (F.obj Z)) Z hc)
  rw [ha, map_zero]

variable [Abelian D] [F.Additive]

/-- The image is closed under finite sums, so the finitely many coefficients
of a basis are all detected by one value of the functor. -/
theorem dominant_of_coefficients
    (h : (⨆ Z : D, coefficientSpace e (F.obj Z)) = ⊤) : IsDominant F := by
  have : Nonempty D := ⟨0⟩
  let W : D → Submodule k C := fun Z : D => coefficientSpace e (F.obj Z)
  have dir : Directed (· ≤ ·) W := by
    intro U V
    refine ⟨U ⊞ V, ?_, ?_⟩
    · exact coefficientSpace_mono e (F.map (biprod.inl : U ⟶ U ⊞ V))
    · exact coefficientSpace_mono e (F.map (biprod.inr : V ⟶ U ⊞ V))
  intro X
  let b := Module.finBasis k X.obj
  let I := Fin (Module.finrank k X.obj)
  choose c hc using fun p : I × I => X.property.2 (b p.1) (b.coord p.2)
  choose Z hZ using fun p : I × I =>
    (Submodule.mem_iSup_of_directed W dir (x := c p)).mp
      (by change c p ∈ ⨆ U : D, coefficientSpace e (F.obj U); rw [h]; exact Submodule.mem_top)
  obtain ⟨U, hu⟩ := dir.finite_le Z
  have ha (a : A) (hz : ∀ y : (F.obj U).obj, a • y = 0) (x : X.obj) : a • x = 0 := by
    have hz' := (annihilates_iff e (F.obj U) a).mp hz
    have kill (i : I) : a • b i = 0 := by
      apply b.repr.injective
      ext j
      rw [map_zero, Finsupp.zero_apply]
      exact (hc (i, j) a).trans (hz' (hu (i, j) (hZ (i, j))))
    rw [← b.sum_repr x, Finset.smul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_comm a, kill, smul_zero]
  obtain ⟨n, S, i, p, mi, ep⟩ := subquotient_of_annihilator e X (F.obj U) ha
  let V (_ : Fin n) := U
  exact ⟨⨁ V, S, i ≫ (F.mapBiproduct V).inv, p, inferInstance, ep⟩

/-- If the actions on the values of an additive functor jointly detect
every element of the dual algebra, the functor is dominant. -/
theorem dominant_of_separates
    (h : ∀ a : A, (∀ Z : D, ∀ x : (F.obj Z).obj, a • x = 0) → a = 0) : IsDominant F :=
  dominant_of_coefficients e F (iSup_coefficients_of_separates e F h)

end Dominance

end CatLib.finiteRational
