module

public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Data.Sigma.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.NoncommCoprod

/-!
# Circle holonomy in finite gauge theory

The holonomy of a flat field on a product with a circle consists of a
representation `ρ` of the first factor and a loop holonomy `g` centralizing
its image. This is the group-theoretic input to the trace calculation in
untwisted finite gauge theory. See Freed–Quinn, *Chern–Simons Theory with
Finite Gauge Group*, https://arxiv.org/abs/hep-th/9111004.
-/

@[expose] public section
namespace CatLib.TQFT.FiniteGauge
open Multiplicative MonoidHom

/-- A representation of the infinite cyclic group is determined by
the holonomy of the positive generator `1 : ℤ`. -/
def cyclicHolonomy (G : Type*) [Group G] : (Multiplicative ℤ →* G) ≃ G :=
  (zpowersHom G).symm

variable (Γ G : Type*) [Group Γ] [Group G]

/-- Restriction to `Γ` and evaluation on the circle generator classify
representations of `Γ × ℤ`. The inverse sends `(a,n)` to `ρ(a) * g^n`. -/
def circleHolonomy :
    (Γ × Multiplicative ℤ →* G) ≃ Σ ρ : Γ →* G, {g : G // ∀ a, Commute g (ρ a)} where
  toFun f :=
    ⟨f.comp (inl Γ _), cyclicHolonomy G (f.comp (inr Γ _)),
      fun a => ((commute_inl_inr a (ofAdd (1 : ℤ))).map f).symm⟩
  invFun p := p.1.noncommCoprod (zpowersHom G p.2.val)
    (fun a n => (p.2.property a).symm.zpow_right n.toAdd)
  left_inv f := by
    apply MonoidHom.ext
    intro x
    change f (x.1, 1) * zpowersHom G ((zpowersHom G).symm (f.comp (inr Γ _))) x.2 = f x
    rw [Equiv.apply_symm_apply, comp_apply, inr_apply, ← map_mul]
    simp
  right_inv p := by
    apply Sigma.subtype_ext
    · exact noncommCoprod_comp_inl _ _ _
    · change p.1 1 * p.2.val ^ (1 : ℤ) = p.2.val
      simp

/-- The first coordinate restricts the representation to `a ↦ (a,0)`. -/
theorem circleHolonomy_fst (f : Γ × Multiplicative ℤ →* G) (a : Γ) :
    (circleHolonomy Γ G f).1 a = f (a, 1) := rfl

/-- The second coordinate is holonomy on the positively oriented circle. -/
theorem circleHolonomy_snd (f : Γ × Multiplicative ℤ →* G) :
    (circleHolonomy Γ G f).2.val = f (1, ofAdd 1) := rfl

/-- Rebuilding the representation uses the integer winding number. -/
theorem circleHolonomy_symm_apply
    (p : Σ ρ : Γ →* G, {g : G // ∀ a, Commute g (ρ a)})
    (a : Γ) (n : ℤ) :
    (circleHolonomy Γ G).symm p (a, ofAdd n) = p.1 a * p.2.val ^ n := rfl

/-- A finitely generated group has only finitely many representations into
a finite group. Restriction to any finite generating set is injective. -/
theorem finite_hom_of_fg [Group.FG Γ] [Finite G] : Finite (Γ →* G) := by
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG Γ)
  let : Finite s := hfin
  apply Finite.of_injective (fun f : Γ →* G => fun a : s => f a)
  intro f g h
  exact MonoidHom.eq_of_eqOn_dense hs fun a ha => congrFun h ⟨a, ha⟩

end CatLib.TQFT.FiniteGauge
