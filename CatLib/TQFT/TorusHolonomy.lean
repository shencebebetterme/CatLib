module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.Group.End

/-!
# Holonomies on the torus lattice

For the lattice `ℤ^ι` of a torus, a based flat `G`-field is described
by commuting holonomies. Changing the basepoint trivialization conjugates
them simultaneously. The algebraic description works even for infinite `G`.
Compare Freed and Quinn, *Chern–Simons theory with finite gauge group*, §1.
-/

@[expose] public section
noncomputable section

namespace CatLib.TQFT.FiniteGauge
open Multiplicative
open scoped Classical

variable (ι G : Type*) [Fintype ι]

section Group
variable [Group G]

/-- Evaluation on the coordinate generators identifies `Hom(ℤ^ι, G)` with
the commuting `ι`-tuples of elements of `G`. -/
def torusHolonomy :
    ((ι → Multiplicative ℤ) →* G) ≃ {f : ι → G // ∀ i j, Commute (f i) (f j)} :=
  (MonoidHom.noncommPiCoprodEquiv (M := G) (N := fun _ : ι => Multiplicative ℤ)).symm.trans <|
    (Equiv.piCongrRight fun _ : ι => (zpowersHom G).symm).subtypeEquiv <| by
      intro ρ
      change _ ↔ ∀ i j, Commute (ρ i (ofAdd 1)) (ρ j (ofAdd 1))
      constructor
      · intro h i j
        by_cases hij : i = j
        · subst j
          exact Commute.refl _
        exact h hij _ _
      · intro h i j _ x y
        rw [MonoidHom.apply_mint G (ρ i) x, MonoidHom.apply_mint G (ρ j) y]
        exact (h i j).zpow_zpow _ _

/-- The `i`-th holonomy is the monodromy `ρ(eᵢ)`. -/
theorem torusHolonomy_apply [d : DecidableEq ι] (ρ : (ι → Multiplicative ℤ) →* G) (i : ι) :
    (torusHolonomy ι G ρ).val i = ρ (Pi.mulSingle i (ofAdd 1)) := by
  have eq : d = Classical.typeDecidableEq ι := Subsingleton.elim _ _
  subst d
  rfl

/-- On a loop winding `m` times around coordinate `i`, the value is `gᵢ^m`. -/
@[simp] theorem torusHolonomy_symm_mulSingle [DecidableEq ι]
    (f : {f : ι → G // ∀ i j, Commute (f i) (f j)}) (i : ι) (m : ℤ) :
    (torusHolonomy ι G).symm f (Pi.mulSingle i (ofAdd m)) = f.val i ^ m := by
  let ρ := (torusHolonomy ι G).symm f
  have eq : ρ (Pi.mulSingle i (ofAdd 1)) = f.val i := by
    rw [← torusHolonomy_apply, show torusHolonomy ι G ρ = f from Equiv.apply_symm_apply _ _]
  exact (MonoidHom.apply_mint G
    (ρ.comp (MonoidHom.mulSingle (fun _ : ι => Multiplicative ℤ) i)) (ofAdd m)).trans
      (congrArg (· ^ m) eq)

/-- Changing the coefficient group by `φ` sends holonomies `gᵢ` to `φ(gᵢ)`. -/
theorem torusHolonomy_comp {H : Type*} [Group H] (φ : G →* H)
    (ρ : (ι → Multiplicative ℤ) →* G) :
    (torusHolonomy ι H (φ.comp ρ)).val = φ ∘ (torusHolonomy ι G ρ).val := rfl

/-- A gauge change `g` acts on every coordinate by `hᵢ ↦ g hᵢ g⁻¹`. -/
theorem torusHolonomy_conj (g : G) (ρ : (ι → Multiplicative ℤ) →* G) (i : ι) :
    (torusHolonomy ι G ((MulAut.conj g).toMonoidHom.comp ρ)).val i =
      g * (torusHolonomy ι G ρ).val i * g⁻¹ := rfl

end Group

section CommGroup
variable [CommGroup G]

/-- For abelian `G`, arbitrary holonomies give a representation of `ℤ^ι`. -/
def commTorusHolonomy : ((ι → Multiplicative ℤ) →* G) ≃ (ι → G) :=
  (torusHolonomy ι G).trans (Equiv.subtypeUnivEquiv fun _ _ _ => Commute.all _ _)

/-- The abelian equivalence still evaluates on `eᵢ`. -/
theorem commTorusHolonomy_apply [DecidableEq ι] (ρ : (ι → Multiplicative ℤ) →* G) (i : ι) :
    commTorusHolonomy ι G ρ i = ρ (Pi.mulSingle i (ofAdd 1)) :=
  torusHolonomy_apply ι G ρ i

/-- The holonomy of a loop with winding numbers `nᵢ` is `∏ᵢ gᵢ^nᵢ`. -/
theorem commTorusHolonomy_symm_apply (f : ι → G) (n : ι → Multiplicative ℤ) :
    (commTorusHolonomy ι G).symm f n = ∏ i, f i ^ (n i).toAdd := by
  change Finset.univ.noncommProd (fun i => f i ^ (n i).toAdd)
    (fun _ _ _ _ _ => Commute.all _ _) = _
  exact Finset.noncommProd_eq_prod _ _

end CommGroup
end CatLib.TQFT.FiniteGauge
