/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:46:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProcyclicFrobenius
public import CatLib.FusionCategory.Frobenius.ProfiniteAction
public import Mathlib.GroupTheory.SemidirectProduct

/-! # The arithmetic semidirect product

Every continuous automorphism of a topologically finitely generated
profinite group acts as Frobenius in a split extension by the profinite
integers. The topology on the total group is the product topology.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set

variable {P G : Type} [Group P] [TopologicalSpace P] [Group G]

structure ArithmeticAction (φ : P ≃ₜ* P) where
  act : ProInt →* MulAut P
  cont : Continuous fun a : ProInt × P => act a.1 a.2
  gen : act frobenius = φ.toMulEquiv

namespace ArithmeticAction

theorem exists_of_dense [CompactSpace P] [T2Space P] [IsTopologicalGroup P]
    [TotallyDisconnectedSpace P] [Group.FG G] (s : G →* P) (d : DenseRange s)
    (φ : P ≃ₜ* P) : Nonempty (ArithmeticAction φ) := by
  let f : MulAut P := φ.toMulEquiv
  have c (n : ℤ) : Continuous (f^n) := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero]; exact continuous_id
    | succ n ih => rw [zpow_add_one]; exact ih.comp φ.continuous
    | pred n ih => rw [zpow_sub,zpow_one]; exact ih.comp φ.symm.continuous
  obtain ⟨A,h,e⟩ := extend_action (zpowersHom _ f) (fun z => c z.toAdd) s d
  exact ⟨⟨A,h,(e (Multiplicative.ofAdd 1)).trans (zpow_one f)⟩⟩

variable {φ : P ≃ₜ* P} (A : ArithmeticAction φ)

def Total := P ⋊[A.act] ProInt

instance : Group A.Total := inferInstanceAs (Group (P ⋊[A.act] ProInt))

def pair : A.Total ≃ P × ProInt := SemidirectProduct.equivProd (φ := A.act)

instance : TopologicalSpace A.Total := TopologicalSpace.induced A.pair inferInstance

def coords : A.Total ≃ₜ P × ProInt where
  toEquiv := A.pair
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr (by
    change Continuous (A.pair ∘ A.pair.symm)
    simpa using (continuous_id : Continuous (id : P × ProInt → P × ProInt)))

instance [CompactSpace P] : CompactSpace A.Total := A.coords.symm.compactSpace
instance [T2Space P] : T2Space A.Total := A.coords.symm.t2Space
instance [TotallyDisconnectedSpace P] : TotallyDisconnectedSpace A.Total :=
  A.coords.symm.totallyDisconnectedSpace

def left (a : A.Total) := (A.coords a).1
def right : A.Total →* ProInt := @SemidirectProduct.rightHom _ _ _ _ A.act
def embed : P →* A.Total := @SemidirectProduct.inl _ _ _ _ A.act
def sectionMap : ProInt →* A.Total := @SemidirectProduct.inr _ _ _ _ A.act

theorem continuous_left : Continuous A.left := A.coords.continuous.fst
theorem continuous_right : Continuous A.right := A.coords.continuous.snd

theorem continuous_embed : Continuous A.embed :=
  continuous_induced_rng.mpr (continuous_id.prodMk continuous_const)

theorem continuous_section : Continuous A.sectionMap :=
  continuous_induced_rng.mpr (continuous_const.prodMk continuous_id)

theorem mul_left (x y : A.Total) :
    A.left (x*y) = A.left x * A.act (A.right x) (A.left y) := rfl

instance [IsTopologicalGroup P] : IsTopologicalGroup A.Total where
  continuous_mul := continuous_induced_rng.mpr
    (((A.continuous_left.comp continuous_fst).mul
      (A.cont.comp ((A.continuous_right.comp continuous_fst).prodMk
        (A.continuous_left.comp continuous_snd)))).prodMk
      ((A.continuous_right.comp continuous_fst).mul (A.continuous_right.comp continuous_snd)))
  continuous_inv := continuous_induced_rng.mpr
    ((A.cont.comp (A.continuous_right.inv.prodMk A.continuous_left.inv)).prodMk
      A.continuous_right.inv)

theorem ker_right : A.right.ker = A.embed.range :=
  (SemidirectProduct.range_inl_eq_ker_rightHom (φ := A.act)).symm

theorem normal {s : G →* P} (d : DenseRange s) : NormalImage (A.embed.comp s) := by
  intro a g
  have mem : a * A.embed (s g) * a⁻¹ ∈ A.right.ker := by
    have m : A.right (A.embed (s g)) = 1 := rfl
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,m,mul_one,mul_inv_cancel]
  rw [A.ker_right] at mem
  obtain ⟨y,hy⟩ := mem
  change a * A.embed (s g) * a⁻¹ ∈ closure (range (A.embed ∘ s))
  rw [range_comp,← hy]
  exact image_closure_subset_closure_image A.continuous_embed ⟨y,d y,rfl⟩

end ArithmeticAction
end CatLib.Frobenius.External.Companion
