/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:16:42 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Symbols
public import CatLib.Models.TambaraYamagami.Table
public import CatLib.TensorCategory.Recoupling.Pentagon

/-! # Isomorphisms of Tambara–Yamagami parameters

Tambara and Yamagami, *Tensor categories with fusion rules of self-duality
for finite abelian groups*, J. Algebra 209 (1998), 692–707.

The label `m` is determined by the fusion rules, even for the trivial group.
The entries `F(a,m,b;m)` recover the bicharacter. Two mutually cancelling
vertex rescalings recover the scalar `τ` from a product of entries. Thus
arbitrary changes of trivalent bases give the same relation on these standard
associators as strict relabeling. The coefficient argument itself does not
require the pentagon.
-/

@[expose] public section
namespace CatLib.TambaraYamagami
open Label Recoupling

section Labels
variable {A B : Type*} [AddGroup A] [AddGroup B]

/-- An additive equivalence relabels the group sector and fixes `m`. -/
def labelEquiv (e : A ≃+ B) : Label A ≃ Label B where
  toFun
    | .grp a => .grp (e a)
    | .duality => .duality
  invFun
    | .grp b => .grp (e.symm b)
    | .duality => .duality
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

@[simp] theorem labelEquiv_grp (e : A ≃+ B) (a : A) :
    labelEquiv e (.grp a) = .grp (e a) := rfl

@[simp] theorem labelEquiv_duality (e : A ≃+ B) :
    labelEquiv e .duality = .duality := rfl

@[simp] theorem labelEquiv_dual (e : A ≃+ B) (a : Label A) :
    labelEquiv e (dual a) = dual (labelEquiv e a) := by
  cases a <;> simp [dual]

variable [DecidableEq A] [DecidableEq B]

/-- Every label change induced by a group isomorphism preserves `N(x,y,z)`. -/
@[simp] theorem labelEquiv_fusion (e : A ≃+ B) (x y z : Label A) :
    fusion (labelEquiv e x) (labelEquiv e y) (labelEquiv e z) = fusion x y z := by
  cases x <;> cases y <;> cases z <;> simp [← map_add]

/-- An arbitrary permutation preserving fusion must preserve the duality label.
Indeed `m ⊗ m` contains every group label, whereas the product of group labels
never contains `m`. -/
theorem map_duality_of_fusion (e : Label A ≃ Label B)
    (h : ∀ x y z, fusion (e x) (e y) (e z) = fusion x y z) : e .duality = .duality := by
  obtain ⟨x, hx⟩ := e.surjective .duality
  cases x with
  | duality => exact hx
  | grp a =>
    cases hm : e .duality with
    | duality => rfl
    | grp b => simpa [hx, hm] using h .duality .duality (.grp a)

/-- The group is recovered functorially from the fusion labels. Every
fusion-preserving bijection is induced by a unique additive equivalence. -/
theorem existsUnique_labelEquiv (e : Label A ≃ Label B)
    (h : ∀ x y z, fusion (e x) (e y) (e z) = fusion x y z) :
    ∃! f : A ≃+ B, labelEquiv f = e := by
  have hm := map_duality_of_fusion e h
  have hg (a : A) : ∃ b : B, e (.grp a) = .grp b := by
    cases he : e (.grp a) with
    | grp b => exact ⟨b, rfl⟩
    | duality => cases e.injective (he.trans hm.symm)
  choose f hf using hg
  have bij : Function.Bijective f := by
    constructor
    · intro a b hab
      exact Label.grp.inj (e.injective ((hf a).trans ((congrArg Label.grp hab).trans (hf b).symm)))
    · intro b
      obtain ⟨x, hx⟩ := e.surjective (.grp b)
      cases x with
      | duality => cases hm.symm.trans hx
      | grp a => exact ⟨a, Label.grp.inj ((hf a).symm.trans hx)⟩
  have add (a b : A) : f (a+b) = f a + f b := by
    have eq := h (.grp a) (.grp b) (.grp (a+b))
    simp only [hf, fusion_grp_grp_grp, ite_true, ite_eq_left_iff, Nat.zero_ne_one,
      imp_false, not_not] at eq
    exact eq.symm
  let g : A ≃+ B := { Equiv.ofBijective f bij with map_add' := add }
  refine ⟨g, ?_, ?_⟩
  · ext a
    cases a with
    | duality => exact hm.symm
    | grp a => exact (hf a).symm
  · intro v hv
    ext a
    exact Label.grp.inj ((Equiv.congr_fun hv (.grp a)).trans (hf a))

end Labels

variable {A B C k : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [CommRing k]
    {χ : A → A → kˣ} {ψ : B → B → kˣ} {φ : C → C → kˣ} {τ σ ρ : k}

/-- A parameter isomorphism `(A,χ,τ) ≅ (B,ψ,σ)` is an additive isomorphism
`e` with `ψ(e a,e b) = χ(a,b)` and `σ = τ`. -/
structure ParameterIso (χ : A → A → kˣ) (τ : k) (ψ : B → B → kˣ) (σ : k) where
  /-- The isomorphism on the group labels. -/
  equiv : A ≃+ B
  /-- The isometry condition `e*ψ = χ`. -/
  map_pairing (a b : A) : ψ (equiv a) (equiv b) = χ a b
  /-- The scalar, including its sign, is preserved. -/
  map_scalar : σ = τ

namespace ParameterIso

/-- The identity isometry of `(A,χ,τ)`. -/
def refl (χ : A → A → kˣ) (τ : k) : ParameterIso χ τ χ τ :=
  ⟨AddEquiv.refl A, fun _ _ => rfl, rfl⟩

/-- The inverse isometry `e⁻¹ : (B,ψ,σ) ≅ (A,χ,τ)`. -/
def symm (e : ParameterIso χ τ ψ σ) : ParameterIso ψ σ χ τ :=
  ⟨e.equiv.symm, fun a b => by simp [← e.map_pairing], e.map_scalar.symm⟩

/-- The composite isometry `f ∘ e`. -/
def trans (e : ParameterIso χ τ ψ σ) (f : ParameterIso ψ σ φ ρ) : ParameterIso χ τ φ ρ :=
  ⟨e.equiv.trans f.equiv, fun a b => (f.map_pairing _ _).trans (e.map_pairing a b),
    f.map_scalar.trans e.map_scalar⟩

variable [DecidableEq A] [DecidableEq B]

/-- Entrywise equality of the standard associators after relabeling, including
the zero entries on inadmissible paths. -/
theorem map_fSymbol (e : ParameterIso χ τ ψ σ) (a b c d p q : Label A) :
    let r := labelEquiv e.equiv
    fSymbol ψ σ (r a) (r b) (r c) (r d) (r p) (r q) = fSymbol χ τ a b c d p q := by
  dsimp only
  unfold fSymbol
  simp only [labelEquiv_fusion, e.map_scalar]
  congr 1
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> cases q <;>
    simp [e.map_pairing]

end ParameterIso

section Gauge

variable [DecidableEq A] [DecidableEq B]

/-- The entry `F(a,m,b;m) = χ(a,b)` is fixed by every vertex gauge. -/
theorem gauge_pairing (u : Label A → Label A → Label A → kˣ) (a b : A) :
    gaugeTransform u (fSymbol χ τ) (.grp a) .duality (.grp b) .duality .duality .duality =
      (χ a b : k) := by
  rw [gaugeTransform, fSymbol_grp_duality_grp_duality,
    mul_comm (u .duality (.grp b) .duality), mul_inv_cancel, Units.val_one, one_mul]

/-- The product of the `(a,a)` entry of `F(m,m,m;m)` and the unique entry
of `F(m,a,m;a)` equals `τ`. Both the bicharacter and the gauges cancel. -/
theorem gauge_scalar (u : Label A → Label A → Label A → kˣ) (a : A) :
    gaugeTransform u (fSymbol χ τ) .duality .duality .duality .duality (.grp a) (.grp a) *
    gaugeTransform u (fSymbol χ τ) .duality (.grp a) .duality (.grp a) .duality .duality =
      τ := by
  let v := u .duality .duality (.grp a)
  let w := u (.grp a) .duality .duality
  let z := u .duality (.grp a) .duality
  rw [gaugeTransform, gaugeTransform, fSymbol_duality_four_grp_grp,
    fSymbol_duality_grp_duality_grp]
  have h : v*w*(v*z)⁻¹ * (z*v*(w*v)⁻¹) = 1 := by
    rw [mul_comm z v, mul_comm w v, ← mul_assoc, mul_assoc (v*w), inv_mul_cancel,
      mul_one, mul_inv_cancel]
  calc
    _ = τ * (↑(v*w*(v*z)⁻¹ * (z*v*(w*v)⁻¹) : kˣ) : k) *
        (↑((χ a a)⁻¹ * χ a a : kˣ) : k) := by
      simp only [Units.val_mul, v, w, z]
      ac_rfl
    _ = τ := by rw [h, inv_mul_cancel, Units.val_one, mul_one, mul_one]

/-- Two standard TY associators are isomorphic up to arbitrary changes of
trivalent bases iff their parameters are isometric with the same scalar.
Only fusion preservation is imposed on the initial label bijection. -/
theorem nonempty_parameterIso_iff_gauge :
    Nonempty (ParameterIso χ τ ψ σ) ↔
      ∃ (r : Label A ≃ Label B) (u : Label A → Label A → Label A → kˣ),
        (∀ x y z, fusion (r x) (r y) (r z) = fusion x y z) ∧
        ∀ a b c d p q, fSymbol ψ σ (r a) (r b) (r c) (r d) (r p) (r q) =
          gaugeTransform u (fSymbol χ τ) a b c d p q := by
  constructor
  · rintro ⟨e⟩
    exact ⟨labelEquiv e.equiv, 1, labelEquiv_fusion e.equiv,
      fun a b c d p q => by rw [gaugeTransform_one]; exact e.map_fSymbol a b c d p q⟩
  · rintro ⟨r, u, hn, hf⟩
    obtain ⟨e, rfl, _⟩ := existsUnique_labelEquiv r hn
    refine ⟨⟨e, ?_, ?_⟩⟩
    · intro a b
      apply Units.ext
      have t := hf (.grp a) .duality (.grp b) .duality .duality .duality
      rw [gauge_pairing] at t
      simpa only [labelEquiv_grp, labelEquiv_duality, fSymbol_grp_duality_grp_duality] using t
    · have t := gauge_scalar (χ := χ) (τ := τ) u 0
      rw [← hf, ← hf] at t
      simpa only [labelEquiv_grp, labelEquiv_duality, fSymbol_duality_four_grp_grp,
        fSymbol_duality_grp_duality_grp, mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one] using t

/-- Equivalently, it suffices to relabel the fusion coefficients and all
six indices of the normalized associator simultaneously, with no gauge. -/
theorem nonempty_parameterIso_iff_relabel :
    Nonempty (ParameterIso χ τ ψ σ) ↔
      ∃ r : Label A ≃ Label B,
        (∀ x y z, fusion (r x) (r y) (r z) = fusion x y z) ∧
        ∀ a b c d p q, fSymbol ψ σ (r a) (r b) (r c) (r d) (r p) (r q) =
          fSymbol χ τ a b c d p q := by
  constructor
  · rintro ⟨e⟩
    exact ⟨labelEquiv e.equiv, labelEquiv_fusion e.equiv, e.map_fSymbol⟩
  · rintro ⟨r, hn, hf⟩
    exact nonempty_parameterIso_iff_gauge.mpr
      ⟨r, 1, hn, fun a b c d p q => by rw [gaugeTransform_one]; exact hf a b c d p q⟩

end Gauge

end CatLib.TambaraYamagami
