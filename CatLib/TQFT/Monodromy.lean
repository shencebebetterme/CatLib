module

public import CatLib.TQFT.GaugeStates
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Holonomies in the presence of monodromy

For an automorphism `e` of a group `Γ`, use the mapping-torus convention
`t a t⁻¹ = e(a)`. A based field is a representation `ρ : Γ →* G` with
a holonomy `g : G` intertwining `ρ` and `ρ ∘ e` by conjugation.
This is the algebraic part of the finite gauge trace. Compare Freed–Quinn,
*Chern–Simons Theory with Finite Gauge Group*, §2, arXiv:hep-th/9111004.
-/

@[expose] public section
namespace CatLib.TQFT.FiniteGauge
open Multiplicative SemidirectProduct
attribute [local instance] conjugation

variable {Γ : Type*} [Group Γ]

/-- An intertwining relation `f ∘ e = d ∘ f` propagates to all integer powers
of the automorphisms, including the negative windings. -/
theorem intertwine_zpow {G : Type*} [Group G] (f : Γ → G) (e : MulAut Γ) (d : MulAut G)
    (h : ∀ a, f (e a) = d (f a)) (n : ℤ) (a : Γ) :
    f ((e ^ n) a) = (d ^ n) (f a) := by
  have hi (x : Γ) : f (e⁻¹ x) = d⁻¹ (f x) := by
    apply d.injective
    rw [← h, MulAut.apply_inv_self, MulAut.apply_inv_self]
  induction n generalizing a with
  | zero => simp
  | succ n ih => simp only [zpow_add, zpow_one, MulAut.mul_apply, ih, h]
  | pred n ih => simp only [zpow_sub, zpow_one, MulAut.mul_apply, ih, hi]

/-- The semidirect product `Γ ⋊ₑ ℤ` with positive generator acting by `e`. -/
abbrev monodromyGroup (e : MulAut Γ) :=
  Γ ⋊[zpowersHom (MulAut Γ) e] Multiplicative ℤ

/-- Compatibility of `ρ` with `e` on the generator implies the semidirect
product lifting condition on every winding number. -/
theorem monodromy_compatibility {G : Type*} [Group G] (e : MulAut Γ)
    (ρ : Γ →* G) (g : G) (h : g • ρ = ρ.comp e.toMonoidHom) (n : Multiplicative ℤ) :
    ρ.comp (zpowersHom _ e n).toMonoidHom =
      (MulAut.conj (zpowersHom _ g n)).toMonoidHom.comp ρ := by
  ext a
  change ρ ((e ^ n.toAdd) a) = MulAut.conj (g ^ n.toAdd) (ρ a)
  rw [map_zpow]
  exact intertwine_zpow ρ e (MulAut.conj g) (fun b => DFunLike.congr_fun h.symm b) n.toAdd a

variable (G : Type*) [Group G] (e : MulAut Γ)

/-- Restriction to the fiber group and evaluation at the stable letter classify
all homomorphisms `Γ ⋊ₑ ℤ →* G`. The inverse takes `(a,n)` to `ρ(a) gⁿ`. -/
def monodromyHolonomy :
    (monodromyGroup e →* G) ≃
      {p : (Γ →* G) × G // p.2 • p.1 = p.1.comp e.toMonoidHom} where
  toFun f := ⟨(f.comp inl, f (inr (ofAdd 1))), by
    ext a
    change f (inr (ofAdd 1)) * f (inl a) * (f (inr (ofAdd 1)))⁻¹ = f (inl (e a))
    have he : zpowersHom _ e (ofAdd 1) = e := by simp
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv, ← inl_aut, he]⟩
  invFun p := lift p.val.1 (zpowersHom G p.val.2)
    (monodromy_compatibility e _ _ p.property)
  left_inv f := by
    apply SemidirectProduct.hom_ext
    · exact lift_comp_inl _ _ _
    · rw [lift_comp_inr]
      exact (zpowersHom G).apply_symm_apply (f.comp inr)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact lift_comp_inl _ _ _
    · simp

@[simp] theorem monodromyHolonomy_fst (f : monodromyGroup e →* G) :
    (monodromyHolonomy G e f).val.1 = f.comp inl := rfl

@[simp] theorem monodromyHolonomy_snd (f : monodromyGroup e →* G) :
    (monodromyHolonomy G e f).val.2 = f (inr (ofAdd 1)) := rfl

@[simp] theorem monodromyHolonomy_symm_apply
    (p : {p : (Γ →* G) × G // p.2 • p.1 = p.1.comp e.toMonoidHom}) (a : Γ) (n : ℤ) :
    (monodromyHolonomy G e).symm p ⟨a, ofAdd n⟩ = p.val.1 a * p.val.2 ^ n := rfl

/-- Homomorphisms agree if they agree on the fiber and on the positive generator. -/
theorem monodromyHom_ext {G : Type*} [Group G] {e : MulAut Γ}
    {f g : monodromyGroup e →* G} (h : ∀ x, f (inl x) = g (inl x))
    (ht : f (inr (ofAdd 1)) = g (inr (ofAdd 1))) : f = g :=
  (monodromyHolonomy G e).injective (Subtype.ext (Prod.ext (MonoidHom.ext h) ht))

/-- The generator `t` satisfies `t x t⁻¹ = e(x)`. -/
theorem stableLetter_relation (x : Γ) :
    (inr (ofAdd 1) * inl x * (inr (ofAdd 1))⁻¹ : monodromyGroup e) = inl (e x) :=
  DFunLike.congr_fun (monodromyHolonomy _ e (MonoidHom.id _)).property x

section StableLetter
variable {s t : MulAut Γ} (a : Γ) (h : s = MulAut.conj a * t)

/-- Transport from monodromy `s = conj(a) ∘ t` to monodromy `t` by
fixing the fiber and replacing the stable letter by `a` times the target letter. -/
def stableLetterMap (a : Γ) (h : s = MulAut.conj a * t) : monodromyGroup s →* monodromyGroup t :=
  (monodromyHolonomy (monodromyGroup t) s).symm ⟨(inl, inl a * inr (ofAdd 1)), by
    apply MonoidHom.ext
    intro x
    change (inl a * inr (ofAdd 1) * inl x * (inl a * inr (ofAdd 1))⁻¹ : monodromyGroup t) =
      inl (s x)
    rw [h, MulAut.mul_apply, MulAut.conj_apply, map_mul, map_mul, map_inv, mul_inv_rev,
      ← stableLetter_relation t x]
    simp only [mul_assoc]⟩

@[simp] theorem stableLetterMap_inl (x : Γ) : stableLetterMap a h (inl x) = inl x := by
  change inl x * (inl a * inr (ofAdd 1) : monodromyGroup t) ^ (0 : ℤ) = _
  simp

@[simp] theorem stableLetterMap_inr :
    stableLetterMap a h (inr (ofAdd 1)) = inl a * inr (ofAdd 1) := by
  change inl (1 : Γ) * (inl a * inr (ofAdd 1) : monodromyGroup t) ^ (1 : ℤ) = _
  simp

theorem stableLetterMap_leftInverse (b : Γ) (h' : t = MulAut.conj b * s) (hab : a * b = 1) :
    Function.LeftInverse (stableLetterMap b h') (stableLetterMap a h) := by
  have he : (stableLetterMap b h').comp (stableLetterMap a h) = MonoidHom.id _ := by
    apply monodromyHom_ext
    · intro x
      simp
    · simp only [MonoidHom.comp_apply, stableLetterMap_inr, MonoidHom.id_apply, map_mul,
        stableLetterMap_inl]
      rw [← mul_assoc, ← map_mul, hab, map_one, one_mul]
  exact fun x => DFunLike.congr_fun he x

end StableLetter

/-- Changing the basepoint path changes monodromy by an inner automorphism.
The resulting mapping-torus groups are isomorphic via `t ↦ a t`. -/
def changeStableLetter (a : Γ) :
    monodromyGroup (MulAut.conj a * e) ≃* monodromyGroup e :=
  let h : e = MulAut.conj a⁻¹ * (MulAut.conj a * e) := by simp
  { toFun := stableLetterMap a rfl
    invFun := stableLetterMap a⁻¹ h
    left_inv := stableLetterMap_leftInverse a rfl a⁻¹ h (mul_inv_cancel a)
    right_inv := stableLetterMap_leftInverse a⁻¹ h a rfl (inv_mul_cancel a)
    map_mul' := map_mul (stableLetterMap a rfl) }

/-- The finite gauge partition function of the mapping-torus group depends
only on the outer class of the monodromy. -/
theorem partition_monodromy_inner [Finite G] (a : Γ) :
    partition (monodromyGroup (MulAut.conj a * e)) G = partition (monodromyGroup e) G :=
  partition_congr _ G (changeStableLetter e a)

end CatLib.TQFT.FiniteGauge
