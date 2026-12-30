/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:44:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ArithmeticKernel
public import CatLib.FusionCategory.Frobenius.ColoredBraid
public import CatLib.FusionCategory.Frobenius.PureBraid
public import CatLib.CategoryTheory.Monoidal.Braid.Permutation
public import Mathlib.Topology.Instances.ZMod

/-! # A nontrivial prime-to-characteristic quotient for every coloring

The writhe modulo p + 1 detects a square of an Artin generator.
This rules out the point case in a tower for the open configuration
space, including in characteristic two.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open ArtinBraid ColoredBraid
set_option backward.isDefEq.respectTransparency false

variable {n p : ℕ} {I : Type*}

theorem mark_square_ne_one (hp : p.Prime) (w : Fin n → I) (i : Fin (n-1)) :
    ∃ g : stabilizer w, g.val = generator n i ^ 2 ∧ mark (stabilizer w) p g ≠ 1 := by
  let g : stabilizer w := ⟨generator n i ^ 2,by
    change w ∘ endpointPerm n _ = w
    have h : endpointPerm n (generator n i ^ 2) = 1 :=
      squares_le n (Subgroup.subset_normalClosure ⟨i,rfl⟩)
    rw [h]
    rfl⟩
  refine ⟨g,rfl,?_⟩
  let R := Multiplicative (ZMod (p+1))
  have h : Away p R := by
    intro x hx
    refine Primary.trivial hp (MonoidHom.id R) (isOpen_discrete _) ?_ hx
    change ¬ p ∣ Nat.card (ZMod (p+1))
    rw [Nat.card_zmod]
    exact fun d => hp.not_dvd_one ((Nat.dvd_add_right (dvd_refl p)).mp d)
  let f := (Int.castAddHom (ZMod (p+1))).toMultiplicative
  obtain ⟨t,_,e⟩ := h.extend (f.comp ((writhe n).comp (stabilizer w).subtype))
  intro a
  have k := e g
  rw [a,map_one] at k
  change 1 = f (writhe n (generator n i ^ 2)) at k
  rw [map_pow,writhe_generator,map_pow,pow_two] at k
  have bad : (2 : ZMod (p+1)) = 0 := by
    have m : ((1 : ℤ) : ZMod (p+1)) + (1 : ℤ) = 0 :=
      congrArg Multiplicative.toAdd k.symm
    simpa [one_add_one_eq_two] using m
  have dvd : p+1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 _).mp (by simpa using bad)
  exact Nat.not_dvd_of_pos_of_lt (by decide) (Nat.succ_lt_succ hp.one_lt) dvd

theorem prime_braid_nontrivial (hp : p.Prime) (hn : 2 ≤ n) (w : Fin n → I) :
    Nontrivial (primeCompletion (stabilizer w) p) := by
  obtain ⟨g,_,h⟩ := mark_square_ne_one hp w ⟨0,by omega⟩
  exact ⟨_,_,h⟩

end CatLib.Frobenius.External.Companion
