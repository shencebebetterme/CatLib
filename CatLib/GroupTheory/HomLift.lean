/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:05:51 +08:00
-/
module

public import Mathlib.GroupTheory.GroupExtension.Basic

/-! # Homomorphism lifts and pullback extensions

A pointwise lift of a homomorphism need not respect products. The group
of pairs with the specified common image records this distinction. Its
projection is onto precisely when all individual elements lift, and its
splittings are exactly the homomorphic lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.HomLift

variable {E H G : Type*} [Group E] [Group H] [Group G] (p : E →* H) (ρ : G →* H)

/-- Lifts which already respect multiplication. -/
abbrev Lift := {τ : G →* E // p.comp τ = ρ}

/-- Pointwise lifts, without multiplicativity. -/
abbrev Choices := {s : G → E // ∀ g, p (s g) = ρ g}

/-- All compatible pairs. -/
def pullback : Subgroup (G × E) :=
  (ρ.comp (MonoidHom.fst _ E)).eqLocus (p.comp (MonoidHom.snd G _))

def fst : pullback p ρ →* G :=
  (MonoidHom.fst G E).comp (pullback p ρ).subtype

def snd : pullback p ρ →* E :=
  (MonoidHom.snd G E).comp (pullback p ρ).subtype

theorem commutes (x : pullback p ρ) : ρ (fst p ρ x) = p (snd p ρ x) := x.property

theorem ext {x y : pullback p ρ}
    (f : fst p ρ x = fst p ρ y) (g : snd p ρ x = snd p ρ y) : x = y :=
  Subtype.ext (Prod.ext f g)

theorem surjective_iff :
    Function.Surjective (fst p ρ) ↔ ∀ g, ρ g ∈ p.range := by
  constructor
  · intro h g
    obtain ⟨x,rfl⟩ := h g
    exact ⟨_,(commutes p ρ x).symm⟩
  · intro h g
    obtain ⟨x,hx⟩ := h g
    exact ⟨⟨(g,x),hx.symm⟩,rfl⟩

theorem choices_iff : Nonempty (Choices p ρ) ↔ ∀ g, ρ g ∈ p.range := by
  rw [nonempty_subtype]
  exact (Classical.skolem (p := fun (g : G) (x : E) => p x = ρ g)).symm

/-- The kernel of the original homomorphism embeds in the pullback. -/
def inl : p.ker →* pullback p ρ :=
  MonoidHom.mk' (fun a => ⟨(1,a.val),(map_one ρ).trans (MonoidHom.mem_ker.mp a.property).symm⟩)
    fun _ _ => Subtype.ext (Prod.ext (one_mul _).symm rfl)

theorem inl_injective : Function.Injective (inl p ρ) :=
  fun _ _ h => Subtype.ext (congrArg (snd p ρ) h)

theorem range_inl : (inl p ρ).range = (fst p ρ).ker := by
  apply SetLike.ext
  intro a
  constructor
  · rintro ⟨b,rfl⟩
    exact MonoidHom.mem_ker.mpr rfl
  · intro h
    have f := MonoidHom.mem_ker.mp h
    have q : p (snd p ρ a) = 1 := (commutes p ρ a).symm.trans (by rw [f,map_one])
    exact ⟨⟨_,q⟩,ext p ρ f.symm rfl⟩

variable {p ρ} (h : ∀ g, ρ g ∈ p.range)

/-- The obstruction extension, assuming just pointwise liftability. -/
def extension : GroupExtension p.ker (pullback p ρ) G where
  inl := inl p ρ
  rightHom := fst p ρ
  inl_injective := inl_injective p ρ
  range_inl_eq_ker_rightHom := range_inl p ρ
  rightHom_surjective := (surjective_iff p ρ).mpr h

/-- A splitting provides compatible lifts of all group elements. -/
def splittingEquiv : (extension h).Splitting ≃ Lift p ρ where
  toFun s := ⟨(snd p ρ).comp s.toMonoidHom, DFunLike.ext _ _ fun g =>
    (commutes p ρ (s g)).symm.trans (congrArg ρ (s.rightHom_splitting g))⟩
  invFun τ :=
    ⟨MonoidHom.mk' (fun g => ⟨(g,τ.val g),(DFunLike.congr_fun τ.property g).symm⟩)
      (fun g j => Subtype.ext (Prod.ext rfl (map_mul τ.val g j))),fun _ => rfl⟩
  left_inv s := DFunLike.ext _ _ fun g => ext p ρ (s.rightHom_splitting g).symm rfl
  right_inv _ := Subtype.ext (DFunLike.ext _ _ fun _ => rfl)

include h in
/-- If the original map is injective, liftable elements have unique
lifts and the group law holds automatically. -/
theorem unique_of_injective (inj : Function.Injective p) :
    Nonempty (Unique (Lift p ρ)) := by
  let s := ((choices_iff p ρ).mpr h).some
  have m (g j : G) : s.val (g*j) = s.val g * s.val j := by
    apply inj
    rw [s.property,map_mul,map_mul,s.property,s.property]
  exact ⟨⟨⟨⟨MonoidHom.mk' s.val m, DFunLike.ext _ _ s.property⟩⟩,
    fun τ => Subtype.ext (DFunLike.ext _ _ fun g =>
      inj ((DFunLike.congr_fun τ.property g).trans (s.property g).symm))⟩⟩

section

variable {A : Type*} [Group A] (φ : E →* A) (tr : p.ker ≤ φ.ker)

include tr in
theorem ker_fst_le : (fst p ρ).ker ≤ (φ.comp (snd p ρ)).ker := by
  rw [← range_inl]
  rintro _ ⟨a,rfl⟩
  exact tr a.property

/-- Any invariant trivial on the kernel gives a homomorphism on the
acting group, even in the absence of a multiplicative lift. -/
def descend : G →* A :=
  (fst p ρ).liftOfSurjective ((surjective_iff _ _).mpr h)
    ⟨φ.comp (snd p ρ), ker_fst_le φ tr⟩

theorem descend_apply (g : G) (a : E) (ha : p a = ρ g) :
    descend h φ tr g = φ a := by
  let q : pullback p ρ := ⟨(g,a),ha.symm⟩
  change descend h φ tr (fst p ρ q) = (φ.comp (snd p ρ)) q
  exact (fst p ρ).liftOfRightInverse_comp_apply _ _ _ q

end

end CatLib.HomLift
