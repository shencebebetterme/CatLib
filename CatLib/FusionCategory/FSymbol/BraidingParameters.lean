/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:38:15 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.NormalFormBraiding
public import CatLib.FusionCategory.FSymbol.TwistOfSymbols
public import CatLib.FusionCategory.Grothendieck.MarkedRibbonChoices
public import CatLib.FusionCategory.Grothendieck.RealizationClasses
public import CatLib.Modular.PositiveTwist

/-! # Detecting braidings by marked twists

The hexagon identities can be solved in any fixed normal form.
If a parameter recovers all crossing coefficients, it separates actual
braidings. A family of marked ribbon realizations gives surjectivity
when the parameter is a twist on one distinguished simple.
-/

@[expose] public section
noncomputable section
open CategoryTheory CatLib FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

namespace FSymbol.NormalForm
variable {k S I : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {e : S} {family : I → S → S → S → S → S → S → k}
    {C : Type*} [Category* C] [FusionCategory k C]
    (P : NormalForm k N e family C)

/-- Recovering all crossing coefficients from one parameter suffices for injectivity. -/
theorem injective_of_crossings {T : Type*} {f : BraidedCategory C → T}
    (read : T → S → S → S → k) (rec : ∀ b, P.basis.crossings b = read (f b)) :
    Function.Injective f := by
  intro b c h
  apply P.basis.crossings_injective P.generates
  rw [rec,rec,h]

/-- Identify twist coefficients in a normal form with the marked scalars. -/
theorem twist_eq_mark [IsAlgClosed k] [BraidedCategory C] (r : RibbonStructure C)
    {i : S → SimpleClass C} (obj : ∀ a, P.basis.X a = (i a).rep) (a : S) :
    P.basis.twist r.toBraidingTwist a = FusionCenter.twistScalar k r (i a) := by
  let := BraidedFusionCategory.ofExisting k C
  exact (twistScalar_of_iso r _ (eqToIso (obj a).symm)
    (P.basis.twist_app P.generates r.toBraidingTwist a)).symm

end FSymbol.NormalForm

namespace CatLib.Categorification
open FusionTable
universe u v w

/-- A separating twist parameter realizes all braidings if its allowed values
occur on ribbon categories related by equivalences preserving the marking. -/
def braidingsEquivOfTwist {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    {n : ℕ} {t : FusionTable n} {e d} {l : t.Laws e d}
    (Q : Categorification l.basedRingData k C)
    {allowed : k → Prop} {param : BraidedCategory C → Subtype allowed}
    (inj : Function.Injective param) (j : Fin n)
    (read : ∀ b, letI : BraidedCategory C := b
                 ∀ r : RibbonStructure C, (param b : k) = twistScalar k r (Q.indices j))
    (realize : ∀ z : Subtype allowed, ∃ M : RibbonRealization.{u,v,w} k l,
      Q.BasedEquivalent M.identification ∧ twistScalar k M.ribbon (M.labels j) = z) :
    BraidedCategory C ≃ Subtype allowed := by
  refine Equiv.ofBijective param ⟨inj,?_⟩
  intro z
  obtain ⟨M,h,eq⟩ := realize z
  obtain ⟨⟨b,r⟩,_,_,tw⟩ := h.ribbonChoices M.ribbon
  exact ⟨b,Subtype.ext ((read b r).trans ((tw j).trans eq))⟩

end CatLib.Categorification
