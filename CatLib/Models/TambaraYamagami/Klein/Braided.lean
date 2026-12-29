/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:07:15 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Klein.Quadratics
public import CatLib.Models.TambaraYamagami.Klein.Tensor

/-! # Braiding isometry classes on the Klein four-group

Each of the five isometry types of refinements has two scalar signs
and two square roots. All twenty choices are realized, and the sign
and root both survive changes of basis. -/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami.Klein
open Bicharacter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The two choices of exchange on the unit channel of the duality square. -/
abbrev Root (s : Shape) (ε : ℤˣ) := {α : ℂ // α ^ 2 = cyclicTau 4 ε * s.gauss}

theorem root_square_ne_zero (s : Shape) (ε : ℤˣ) : cyclicTau 4 ε * s.gauss ≠ 0 := by
  rw [← s.sum]
  exact BraidingParameter.square_ne_zero (τ:=cyclicTau 4 ε) s.refinement

def rootSigns {I : Type} (s : I → Shape) (ε : I → ℤˣ) :
    I × ℤˣ ≃ Σ i, Root (s i) (ε i) :=
  (Equiv.sigmaEquivProd I ℤˣ).symm.trans (Equiv.sigmaCongrRight
    fun i => signedRoots (root_square_ne_zero (s i) (ε i)))

theorem card_roots {I : Type} (s : I → Shape) (ε : I → ℤˣ) :
    Nat.card (Σ i, Root (s i) (ε i)) = Nat.card I * 2 := by
  rw [Nat.card_congr (rootSigns s ε).symm,Nat.card_prod,
    show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card]; decide]

abbrev BraidedLabel := Σ p : Shape × ℤˣ, Root p.1 p.2

/-- Independent signs for τ and the choice of square root. -/
def braidedSigns : (Shape × ℤˣ) × ℤˣ ≃ BraidedLabel := rootSigns Prod.fst Prod.snd

theorem braidedSigns_root (s : Shape) (ε δ : ℤˣ) :
    (braidedSigns ((s,ε),δ)).2.val =
      (δ.val : ℂ) * (cyclicTau 4 ε * s.gauss) ^ (2⁻¹ : ℂ) := rfl

def underlying (p : BraidedLabel) : TensorLabel := (p.1.1.form,p.1.2)

def braidedData (p : BraidedLabel) : BraidedData K :=
  ⟨tensorData (underlying p),⟨exponent,p.1.1.refinement,p.2.val,by
    change p.2.val ^ 2 = cyclicTau 4 p.1.2 * (∑ x, (p.1.1.refinement.val x : ℂ))
    rw [Shape.sum]
    exact p.2.property⟩⟩

theorem braided_normal_form (P : BraidedData K) :
    ∃ p : BraidedLabel, Nonempty (BraidingIso P.exchange (braidedData p).exchange) := by
  obtain ⟨f,ε,⟨i⟩⟩ := tensor_normal_form P.toTensorData
  let q : Refinements f.pairing := ⟨fun x => P.exchange.q.val (i.equiv.symm x),by
    intro x y
    dsimp only
    rw [map_add,P.exchange.q.property,← i.map_pairing,AddEquiv.apply_symm_apply,
      AddEquiv.apply_symm_apply]⟩
  obtain ⟨s,u,h,m⟩ := shape_of_refinement f q
  let v := i.equiv.trans u
  have w (x : K) : s.refinement.val (v x) = P.exchange.q.val x := by
    simpa [q,v] using m (i.equiv x)
  have a : P.exchange.α ^ 2 = cyclicTau 4 ε * s.gauss := by
    rw [P.exchange.square,Lens.square,i.map_scalar,← s.sum,
      ← v.toEquiv.sum_comp (fun x => (s.refinement.val x : ℂ))]
    exact congrArg (P.τ * ·) (Finset.sum_congr rfl (fun x _ => congrArg Units.val (w x).symm))
  exact ⟨⟨(s,ε),⟨P.exchange.α,a⟩⟩,
    ⟨⟨⟨v,fun x y => (h _ _).trans (i.map_pairing x y),i.map_scalar⟩,w,rfl⟩⟩⟩

theorem braided_bijective :
    Function.Bijective (fun p : BraidedLabel => (braidedData p).orbit) := by
  constructor
  · rintro ⟨⟨s,ε⟩,a⟩ ⟨⟨t,η⟩,b⟩ e
    obtain ⟨i⟩ := (BraidedData.orbit_eq_iff _ _).mp e
    have w : s = t := Shape.eq_of_isometry i.equiv i.map_pairing i.map_q
    have h : ε = η := cyclicTau_injective 4 i.map_scalar.symm
    subst t η
    have r : a = b := Subtype.ext i.map_root.symm
    rw [r]
  · intro x
    induction x using Quotient.inductionOn with
    | _ P =>
      obtain ⟨p,h⟩ := braided_normal_form P
      exact ⟨p,((BraidedData.orbit_eq_iff _ _).mpr h).symm⟩

def braidedLabels : BraidedLabel ≃ BraidedData.Classes K := Equiv.ofBijective _ braided_bijective

theorem forget_labels (p : BraidedLabel) :
    BraidedData.forget (braidedLabels p) = tensorLabels (underlying p) := rfl

theorem card_braidedLabel : Nat.card BraidedLabel = 20 := by
  rw [card_roots (I:=Shape × ℤˣ) Prod.fst Prod.snd,Nat.card_eq_fintype_card]
  decide

/-- The remaining parameters over a given tensor category. -/
abbrev Fiber (t : TensorLabel) := Σ s : {s : Shape // s.form = t.1}, Root s.val t.2

def fiberEquiv (t : TensorLabel) : {p : BraidedLabel // underlying p = t} ≃ Fiber t := by
  obtain ⟨f,ε⟩ := t
  refine ⟨?_,fun q => ⟨⟨(q.1.val,ε),q.2⟩,Prod.ext q.1.property rfl⟩,?_,?_⟩
  · rintro ⟨⟨⟨s,η⟩,r⟩,h⟩
    change (s.form,η) = (f,ε) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨⟨s,rfl⟩,r⟩
  · rintro ⟨⟨⟨s,η⟩,r⟩,h⟩
    change (s.form,η) = (f,ε) at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  · rintro ⟨⟨s,h⟩,r⟩
    change s.form = f at h
    subst f
    rfl

theorem card_fiber (t : TensorLabel) :
    Nat.card (Fiber t) = if t.1 = .hyperbolic then 4 else 6 := by
  rw [card_roots (I:={s : Shape // s.form = t.1}) Subtype.val (fun _ => t.2),
    Nat.card_eq_fintype_card]
  have count : ∀ f : Form, Fintype.card {s : Shape // s.form = f} * 2 =
      if f = .hyperbolic then 4 else 6 := by decide
  exact count t.1

end CatLib.TambaraYamagami.Klein
