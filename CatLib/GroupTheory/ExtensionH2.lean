/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:24:13 +08:00
-/
module

public import CatLib.TensorCategory.Extension.TwistedTwo
public import Mathlib.Algebra.Group.MinimalAxioms
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.GroupTheory.Subgroup.Center

/-! # Abelian group extensions and second cohomology (EGNO 1.7.2(iii))

Fix an action of G on the abelian kernel A. A section of an extension has a
factor set, a twisted two-cocycle whose class is independent of the section.
Conversely each cocycle defines a crossed product, isomorphic as an extension
to every extension admitting that factor set. We allow unnormalized sections
and cocycles throughout, matching the inhomogeneous complex.
-/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionH2

universe u v w
variable {G A : Type u} [Group G] [CommGroup A] {ρ : G →* MulAut A}
  {E : Type v} [Group E] {E' : Type w} [Group E']

/-- Conjugation agrees with the prescribed action on the kernel. -/
def HasAction (ρ : G →* MulAut A) (S : GroupExtension A E G) : Prop :=
  ∀ e a, e * S.inl a = S.inl (ρ (S.rightHom e) a) * e

theorem hasAction_iff (S : GroupExtension A E G) :
    HasAction ρ S ↔ S.conjAct = ρ.comp S.rightHom := by
  constructor
  · intro h
    ext e a
    apply S.inl_injective
    rw [S.inl_conjAct_comm, h, mul_inv_cancel_right]
    rfl
  · intro h e a
    have h' := S.inl_conjAct_comm (e := e) (n := a)
    rw [h, MonoidHom.comp_apply] at h'
    rw [h', inv_mul_cancel_right]

/-- In the trivial-action case the kernel is central. -/
theorem hasAction_one_iff (S : GroupExtension A E G) :
    HasAction 1 S ↔ S.inl.range ≤ Subgroup.center E := by
  constructor
  · rintro h _ ⟨a, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun e => h e a
  · intro h e a
    exact Subgroup.mem_center_iff.mp (h ⟨a, rfl⟩) e

section Factor
variable {S : GroupExtension A E G} {S' : GroupExtension A E' G}
  (hS : HasAction ρ S) (σ : S.Section)

/-- The defect of multiplicativity of a section. -/
def factor (g k : G) : A :=
  (σ.mul_mul_mul_inv_mem_range_inl g k).choose

theorem factor_spec (g k : G) : σ g * σ k = S.inl (factor σ g k) * σ (g * k) := by
  rw [show S.inl (factor σ g k) = _ from
    (σ.mul_mul_mul_inv_mem_range_inl g k).choose_spec, inv_mul_cancel_right]

include hS in
theorem factor_cocycle : IsTwistedTwoCocycle ρ (factor σ) := by
  intro g k l
  apply S.inl_injective
  apply mul_right_cancel (b := σ (g * k * l))
  have h := hS (σ g) (factor σ k l)
  rw [σ.rightHom_section] at h
  rw [mul_comm (factor σ (g*k) l), map_mul S.inl, map_mul S.inl, mul_assoc, ← factor_spec,
    ← mul_assoc, ← factor_spec, mul_assoc, mul_assoc g, mul_assoc (S.inl _), ← factor_spec,
    factor_spec σ k l, ← mul_assoc (σ g), h, mul_assoc]

include hS in
/-- Changing a section multiplies the factor set by the coboundary of the change. -/
theorem factor_change (τ : S.Section) (c : G → A) (hc : ∀ g, σ g = S.inl (c g) * τ g)
    (g k : G) : factor σ g k * c (g*k) = factor τ g k * (ρ g (c k) * c g) := by
  apply S.inl_injective
  apply mul_right_cancel (b := τ (g * k))
  rw [map_mul, mul_assoc, ← hc, ← factor_spec, hc g, hc k, mul_assoc,
    ← mul_assoc (τ g), hS, τ.rightHom_section, mul_assoc _ (τ g), factor_spec,
    mul_comm (factor τ g k), mul_comm (ρ g (c k)), map_mul S.inl, map_mul S.inl]
  simp only [mul_assoc]

/-- The extension class calculated using an arbitrary section. -/
def extensionClass (hS : HasAction ρ S) : groupCohomology (twistedCoefficients ρ) 2 :=
  (factor_cocycle hS S.surjInvRightHom).cohomologyClass

theorem extensionClass_eq :
    extensionClass hS = (factor_cocycle hS σ).cohomologyClass := by
  apply (IsTwistedTwoCocycle.cohomologyClass_eq_iff _ _).mpr
  choose c hc using S.surjInvRightHom.exists_eq_inl_mul σ
  exact ⟨c, factor_change hS _ σ c hc⟩

theorem factor_equiv (e : S.Equiv S') : factor (σ.equivComp e) = factor σ := by
  funext g k
  apply S'.inl_injective
  apply mul_right_cancel (b := σ.equivComp e (g*k))
  rw [← factor_spec]
  change e (σ g) * e (σ k) = S'.inl _ * e (σ (g*k))
  rw [← map_mul, factor_spec, map_mul, e.map_inl]

theorem extensionClass_congr (hT : HasAction ρ S') (e : S.Equiv S') :
    extensionClass hS = extensionClass hT := by
  rw [extensionClass_eq hT (S.surjInvRightHom.equivComp e)]
  unfold extensionClass
  congr 1
  exact (factor_equiv _ e).symm

end Factor

section CrossedProduct
variable {j : G → G → A} (hj : IsTwistedTwoCocycle ρ j)

include hj in
theorem one_left (g : G) : j 1 g = j 1 1 := by
  have h := hj 1 1 g
  simpa only [one_mul, map_one, MulAut.one_apply, mul_right_inj] using h.symm

include hj in
theorem one_right (g : G) : j g 1 = ρ g (j 1 1) := by
  have h := hj g 1 1
  simpa only [mul_one, mul_left_inj] using h

/-- The crossed product for a possibly unnormalized two-cocycle. -/
@[ext] structure Crossed (hj : IsTwistedTwoCocycle ρ j) where
  left : A
  right : G

namespace Crossed

instance : Mul (Crossed hj) :=
  ⟨fun x y => ⟨x.left * ρ x.right y.left * j x.right y.right, x.right * y.right⟩⟩

instance : One (Crossed hj) := ⟨⟨(j 1 1)⁻¹, 1⟩⟩

instance : Inv (Crossed hj) :=
  ⟨fun x => ⟨(j 1 1)⁻¹ / (ρ x.right⁻¹ x.left * j x.right⁻¹ x.right), x.right⁻¹⟩⟩

instance : Group (Crossed hj) := by
  apply Group.ofLeftAxioms
  · rintro ⟨a,g⟩ ⟨b,k⟩ ⟨c,l⟩
    apply Crossed.ext
    · change a * ρ g b * j g k * ρ (g*k) c * j (g*k) l =
        a * ρ g (b * ρ k c * j k l) * j g (k*l)
      rw [map_mul ρ, MulAut.mul_apply, map_mul (ρ g), map_mul (ρ g)]
      calc
        _ = a * ρ g b * ρ g (ρ k c) * (j (g*k) l * j g k) := by ac_rfl
        _ = _ := by rw [hj]; ac_rfl
    · exact mul_assoc g k l
  · rintro ⟨a,g⟩
    apply Crossed.ext
    · change (j 1 1)⁻¹ * ρ 1 a * j 1 g = a
      rw [map_one, MulAut.one_apply, one_left hj g, mul_comm _ a, mul_assoc, inv_mul_cancel,
        mul_one]
    · exact one_mul g
  · rintro ⟨a,g⟩
    apply Crossed.ext
    · change (j 1 1)⁻¹ / (ρ g⁻¹ a * j g⁻¹ g) * ρ g⁻¹ a * j g⁻¹ g = (j 1 1)⁻¹
      rw [mul_assoc, div_mul_cancel]
    · exact inv_mul_cancel g

/-- Kernel inclusion, shifted by the value of the cocycle at the identity. -/
def inl : A →* Crossed hj := MonoidHom.mk' (fun a => ⟨a / j 1 1, 1⟩) <| by
  intro a b
  apply Crossed.ext
  · change a * b / j 1 1 = a / j 1 1 * ρ 1 (b / j 1 1) * j 1 1
    rw [map_one, MulAut.one_apply, mul_assoc, div_mul_cancel, div_mul_eq_mul_div]
  · exact (one_mul _).symm

theorem inl_mul (a : A) (x : Crossed hj) :
    inl hj a * x = ⟨a * x.left, x.right⟩ := by
  apply Crossed.ext
  · change a / j 1 1 * ρ 1 x.left * j 1 x.right = a * x.left
    rw [map_one, MulAut.one_apply, one_left hj x.right, mul_right_comm, div_mul_cancel]
  · exact one_mul _

/-- Projection onto the second coordinate. -/
def proj : Crossed hj →* G := MonoidHom.mk' right fun _ _ => rfl

/-- The extension defined by a two-cocycle. -/
def extension : GroupExtension A (Crossed hj) G where
  inl := inl hj
  rightHom := proj hj
  inl_injective := by
    intro a b e
    have h : a / j 1 1 = b / j 1 1 := congrArg left e
    exact div_left_inj.mp h
  range_inl_eq_ker_rightHom := by
    ext ⟨a,g⟩
    change (∃ b, inl hj b = ⟨a,g⟩) ↔ g = 1
    constructor
    · rintro ⟨b,h⟩
      exact (congrArg right h).symm
    · rintro rfl
      exact ⟨a * j 1 1, Crossed.ext (mul_div_cancel_right _ _) rfl⟩
  rightHom_surjective := fun g => ⟨⟨1,g⟩, rfl⟩

theorem hasAction : HasAction ρ (extension hj) := by
  intro x a
  change x * inl hj a = inl hj (ρ x.right a) * x
  rw [inl_mul]
  apply Crossed.ext
  · change x.left * ρ x.right (a / j 1 1) * j x.right 1 = ρ x.right a * x.left
    rw [map_div, one_right hj x.right, mul_assoc, div_mul_cancel, mul_comm]
  · exact mul_one _

def lift : (extension hj).Section := ⟨fun g => ⟨1,g⟩, fun _ => rfl⟩

theorem factor_lift : factor (lift hj) = j := by
  funext g k
  apply (extension hj).inl_injective
  apply mul_right_cancel (b := lift hj (g*k))
  rw [← factor_spec]
  change (⟨1,g⟩ : Crossed hj) * ⟨1,k⟩ = inl hj (j g k) * ⟨1,g*k⟩
  rw [inl_mul]
  exact Crossed.ext (show 1 * ρ g 1 * j g k = j g k * 1 by simp) rfl

theorem extensionClass_eq_class : extensionClass (hasAction hj) = hj.cohomologyClass := by
  rw [extensionClass_eq _ (lift hj)]
  congr 1
  exact factor_lift hj

variable {S : GroupExtension A E G} (hS : HasAction ρ S) (σ : S.Section)

include hS in
theorem mul_section (h : factor σ = j) (x y : Crossed hj) :
    S.inl (x * y).left * σ (x * y).right =
      (S.inl x.left * σ x.right) * (S.inl y.left * σ y.right) := by
  change S.inl (x.left * ρ x.right y.left * j x.right y.right) * σ (x.right*y.right) = _
  rw [map_mul S.inl, map_mul S.inl, mul_assoc, ← congrFun (congrFun h x.right) y.right,
    ← factor_spec,
    mul_assoc (S.inl x.left) (σ x.right), ← mul_assoc (σ x.right), hS (σ x.right),
    σ.rightHom_section]
  simp only [mul_assoc]

/-- The extension is recovered from its factor set by sending (a,g) to i(a)σ(g). -/
def equivOfFactor (hS : HasAction ρ S) (σ : S.Section) (h : factor σ = j) :
    (extension hj).Equiv S := by
  let f : Crossed hj →* E := MonoidHom.mk' (fun x => S.inl x.left * σ x.right)
    (mul_section hj hS σ h)
  apply GroupExtension.Equiv.ofMonoidHom f
  · ext a
    apply mul_right_cancel (b := f (lift hj 1))
    change f (inl hj a) * f _ = S.inl a * f _
    rw [← map_mul, inl_mul]
    change S.inl (a * 1) * σ 1 = S.inl a * (S.inl 1 * σ 1)
    rw [mul_one, map_one S.inl, one_mul]
  · ext x
    change S.rightHom (S.inl x.left * σ x.right) = x.right
    rw [map_mul, S.rightHom_inl, σ.rightHom_section, one_mul]

end Crossed

variable {S : GroupExtension A E G} {T : GroupExtension A E' G}
  (hS : HasAction ρ S) (hT : HasAction ρ T)

/-- All representatives of the extension class arise from actual sections. -/
theorem exists_section_of_class (h : hj.cohomologyClass = extensionClass hS) :
    ∃ σ : S.Section, factor σ = j := by
  let τ := S.surjInvRightHom
  obtain ⟨c,hc⟩ := (hj.cohomologyClass_eq_iff (factor_cocycle hS τ)).mp h
  let σ : S.Section := ⟨fun g => S.inl (c g) * τ g, fun g => by simp⟩
  refine ⟨σ, ?_⟩
  funext g k
  exact mul_right_cancel ((factor_change hS σ τ c (fun _ => rfl) g k).trans (hc g k).symm)

/-- Equality in H² detects precisely isomorphisms inducing identity on kernel and quotient.
The two middle groups can lie in different universes. -/
theorem extensionClass_eq_iff :
    extensionClass hS = extensionClass hT ↔ Nonempty (S.Equiv T) := by
  constructor
  · intro h
    let σ := S.surjInvRightHom
    let hj := factor_cocycle hS σ
    obtain ⟨τ,hτ⟩ := exists_section_of_class hj hT h
    exact ⟨(Crossed.equivOfFactor hj hS σ rfl).symm.trans (Crossed.equivOfFactor hj hT τ hτ)⟩
  · rintro ⟨e⟩
    exact extensionClass_congr hS hT e

/-- The neutral class corresponds to split extensions. -/
theorem extensionClass_eq_zero_iff :
    extensionClass hS = 0 ↔ Nonempty S.Splitting := by
  have h1 : IsTwistedTwoCocycle ρ (1 : G → G → A) := by
    intro g k l
    simp
  have hz : h1.cohomologyClass = 0 := by
    have h := h1.cohomologyClass_mul h1 h1 (one_mul _).symm
    exact (add_left_cancel (h.symm.trans (add_zero _).symm))
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := exists_section_of_class h1 hS (hz.trans h.symm)
    have hm (g k : G) : σ (g*k) = σ g * σ k := by
      rw [factor_spec, hσ, Pi.one_apply, Pi.one_apply, map_one S.inl, one_mul]
    exact ⟨⟨MonoidHom.mk' σ hm, σ.rightInverse_rightHom⟩⟩
  · rintro ⟨s⟩
    have h : factor s.toSection = 1 := by
      funext g k
      apply S.inl_injective
      apply mul_right_cancel (b := s.toSection (g*k))
      rw [← factor_spec, Pi.one_apply, Pi.one_apply, map_one S.inl, one_mul]
      exact (map_mul s g k).symm
    rw [extensionClass_eq hS s.toSection, ← hz]
    congr 1

end CrossedProduct

/-- A group extension with fixed end groups and prescribed action.
The middle group varies with the extension. -/
structure Extension (ρ : G →* MulAut A) where
  middle : Type u
  [group : Group middle]
  seq : GroupExtension A middle G
  action : HasAction ρ seq

attribute [instance] Extension.group

/-- Even when the middle group lives in a larger universe, the crossed product
represents the same equivalence class in the universe of the end groups. -/
theorem exists_representative {S : GroupExtension A E G} (hS : HasAction ρ S) :
    ∃ X : Extension ρ, Nonempty (X.seq.Equiv S) := by
  let hj := factor_cocycle hS S.surjInvRightHom
  exact ⟨⟨Crossed hj, Crossed.extension hj, Crossed.hasAction hj⟩,
    ⟨Crossed.equivOfFactor hj hS _ rfl⟩⟩

variable (ρ)

/-- Equivalence is Mathlib's isomorphism of short exact sequences over fixed ends. -/
def extensionSetoid : Setoid (Extension ρ) where
  r X Y := Nonempty (X.seq.Equiv Y.seq)
  iseqv := {
    refl := fun X => ⟨.refl X.seq⟩
    symm := fun ⟨e⟩ => ⟨e.symm⟩
    trans := fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩ }

/-- Extension classes for the given action. -/
abbrev Classes := Quotient (extensionSetoid ρ)

/-- EGNO Example 1.7.2(iii). Extensions of G by A with action ρ are classified by H²(G,A). -/
def classification : Classes ρ ≃ groupCohomology (twistedCoefficients ρ) 2 := by
  let f : Classes ρ → groupCohomology (twistedCoefficients ρ) 2 :=
    Quotient.lift (fun X => extensionClass X.action) (fun X Y h =>
      (extensionClass_eq_iff X.action Y.action).mpr h)
  apply Equiv.ofBijective f
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ X =>
      induction y using Quotient.inductionOn with
      | _ Y =>
        intro h
        exact Quotient.sound ((extensionClass_eq_iff X.action Y.action).mp h)
  · intro ξ
    obtain ⟨j,hj,rfl⟩ := exists_twistedTwoCocycle_of_class ρ ξ
    exact ⟨Quotient.mk _ ⟨Crossed hj, Crossed.extension hj, Crossed.hasAction hj⟩,
      Crossed.extensionClass_eq_class hj⟩

theorem classification_mk (X : Extension ρ) :
    classification ρ (Quotient.mk _ X) = extensionClass X.action := rfl

/-- The special case of central extensions, by `hasAction_one_iff`. -/
def centralClassification (G A : Type u) [Group G] [CommGroup A] :
    Classes (1 : G →* MulAut A) ≃ groupCohomology (twistedCoefficients (1 : G →* MulAut A)) 2 :=
  classification 1

end CatLib.ExtensionH2
