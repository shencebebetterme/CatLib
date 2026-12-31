/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:05:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalPotentials

/-! # Constructing potentials for every discrete cocycle from one transport -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Spectrum Pencil
variable {n a b c d e i j r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
  {D : Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
  {ρ : Representation ℂ (GroupOf r n) V}

open Sphere Boundary groupCohomology
open External.Companion (incl)
variable {g h : GroupOf r n}

variable {J : Type} [Group J] {S : Hodge.FourForms V r}

abbrev discrete (ρ : Representation ℂ (GroupOf r n) V) : Representation ℂ (Ordered r n) V :=
  ρ.comp (External.Companion.incl _)

variable [FiniteDimensional ℂ V] {H : Type} [AddCommGroup H] [Module ℂ H]
  [FiniteDimensional ℂ H] {B : GroupOf r n → H →ₗ[ℂ] V} {A : (End ℂ H)ˣ}

theorem from_data (hr : 0 < r) (t : Testing κ p r n D f σ) (w : Controls κ p ρ f)
    (j : Framed ρ f U) (m : radial U = 1) (o : Primitive.Choice κ f V r)
    (u : Primitive.Data κ ρ σ.toMonoidHom B U A)
    (z : cocycles₁ (Rep.of (discrete ρ))) (y : H) (v : V)
    (e : ∀ x, discrete ρ x v + z x = v + B (External.Companion.incl _ x) y) :
    Potential o.system.forms f (discrete ρ) z
      (fun g => Primitive.origin ρ B U A g y - v) := by
  constructor
  · intro g i j' hg ij jn hx
    have l := u.primitive (hg.pure w j m) (hx.moves t ij jn) y
    rw [ordered_t] at l
    rw [map_sub]
    change ρ (External.Companion.incl _ (meridian r n i j')) _ - _ - (_ - v) = _
    rw [show z (meridian r n i j') = _ from eq_sub_of_add_eq' (e _)]
    change _ - ρ (External.Companion.incl _ _) v - _ = _ + _ - ρ (External.Companion.incl _ _) v
    rw [← l]
    abel
  intro a b c d g h hg k
  obtain ⟨l,x₀,x₁⟩ := discrete_pair r k.ab k.bc k.cd k.dn
  let p := (External.Companion.incl (Ordered r n)).comp l
  have v₀ := at_pair w k.ab k.bc k.cd k.dn x₀ x₁
  have h₀ : Primitive.Turn σ.toMonoidHom f g h (p (Four.zero r)) (p (Four.one r)) := by
    unfold p
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,x₀,x₁]
    exact k.turn t
  have a := u.period o v₀ h₀ (hg.pure w j m) ((hg.next k).pure w j m) hr t.flip y
  refine ⟨l,x₀,x₁,v₀,?_⟩
  have b := o.system.forms.flat (ρ.comp p) ((discrete ρ).comp l) v₀ v₀ LinearMap.id
    (fun _ _ => rfl) (u.input p y) (restrict z l) (by
      refine ⟨v,fun x => ?_⟩
      change B (External.Companion.incl _ (l x)) y - z (l x) = discrete ρ (l x) v - v
      rw [eq_sub_of_add_eq' (e (l x))]
      abel) false true 1
  rw [sub_sub_sub_cancel_right]
  exact b.symm.trans a

theorem Testing.via_space (t : Testing κ p r n D f σ) (hr : 0 < r)
    (q : D.GoodPrime p) (ne : ℓ ≠ p) (w : Controls κ p ρ f)
    (j : Framed ρ f U) (m : radial U = 1) (o : Primitive.Choice κ f V r)
    (E : H ≃ₗ[ℂ] adicCocycles κ.toRingHom ρ) (Z : adicCocycles κ.toRingHom ρ)
    (z : cocycles₁ (Rep.of (discrete ρ))) (hZ : ∀ x, adicCocycles.eval (External.Companion.incl _ x) Z = z x) :
    ∃ v, Potential o.system.forms f (discrete ρ) z v := by
  have l := j.transport t w.cont
  obtain ⟨R,hR⟩ := t.present hr q ne w.cont w.avoid m l E
  obtain ⟨y,v,hv⟩ := hR.covers Z
  let M := E.toLinearMap.comp (Spectrum.outside R).subtype
  have d : Primitive.Data κ ρ σ.toMonoidHom (Family.value M) U hR.unit.unit :=
    ⟨⟨Family.law M,l,hR.moves,hR.separated⟩,σ.continuous,w.cont,
      fun h => adicCocycles.continuous (M h)⟩
  refine ⟨_,from_data hr t w j m o d z y v ?_⟩
  intro x
  rw [← hZ]
  exact hv (External.Companion.incl _ x)

theorem Testing.potential (t : Testing κ p r n D f σ) (hr : 0 < r)
    (q : D.GoodPrime p) (ne : ℓ ≠ p) (w : Controls κ p ρ f)
    (j : Framed ρ f U) (m : radial U = 1) (o : Primitive.Choice κ f V r)
    (z : cocycles₁ (Rep.of (discrete ρ))) :
    ∃ v, Potential o.system.forms f (discrete ρ) z v := by
  have := ordered_fg r n
  obtain ⟨Z,cZ,hZ⟩ := extend_cocycle w.cont z
  have := space_finite (κ := κ) (ρ := ρ)
  exact t.via_space (H := adicCocycles κ.toRingHom ρ) hr q ne w j m o
    (LinearEquiv.refl ℂ (adicCocycles κ.toRingHom ρ)) ⟨Z,cZ⟩ z hZ

end Association

end CatLib.Frobenius.Growth
