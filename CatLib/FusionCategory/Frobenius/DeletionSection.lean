/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:03:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeletionValues
public import CatLib.FusionCategory.Frobenius.DiskLoopTwist

/-! # Inserting a fourth strand and comparing endpoint permutations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Forget
open ArtinBraid BraidPadding ColoredBraid Disk
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {w : Fin 4 → I}


abbrev add : GroupOn 3 →* GroupOn 4 := back 1 3

theorem perm_add (g : GroupOn 3) : endpointPerm 4 (add g) 3 = 3 ∧
    ∀ i : Fin 3, endpointPerm 4 (add g) i.castSucc = (endpointPerm 3 g i).castSucc := by
  have e : concat (fun _ : Fin 1 => (3 : Fin 4)) (Fin.castSucc : Fin 3 → Fin 4) = id := by
    funext i; fin_cases i <;> rfl
  have h := match_back (fun _ : Fin 1 => (3 : Fin 4)) (Fin.castSucc : Fin 3 → Fin 4) g
  rw [e] at h
  exact ⟨congrFun h 3,fun i => by fin_cases i <;> exact congrFun h _⟩

def Base (j : Sheet) := j = none ∨ j = some 3

theorem act_add {j : Sheet} (hj : Base j) (g : GroupOn 3) : act (add g) j = j := by
  rcases hj with rfl|rfl
  · rfl
  exact congrArg some (perm_add g).1

theorem cut_add {j : Sheet} (hj : Base j) (g : GroupOn 3) : cut (add g) j = g := by
  have hg : g ∈ Subgroup.closure (Set.range (generator 3)) := by
    rw [generator,PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [add,back_generator,cut_gen]
    rcases hj with rfl|rfl <;> fin_cases i <;> rfl
  | one => rw [map_one,cut_one]
  | mul x y _ _ hx hy => rw [map_mul,cut_mul,act_add hj,hx,hy]
  | inv x _ hx => rw [map_inv,cut_inv,← map_inv,act_add hj,hx]

private theorem lower (p : Equiv.Perm (Fin 4)) (h : p 3 = 3) :
    ∃ g : GroupOn 3, endpointPerm 4 (add g) = p := by
  have lt (i : Fin 3) : (p i.castSucc).val < 3 := by
    have t : p i.castSucc ≠ 3 := (p.injective.ne i.castSucc_ne_last).trans_eq h
    omega
  let q : Fin 3 → Fin 3 := fun i => ⟨_,lt i⟩
  have e (i : Fin 3) : (q i).castSucc = p i.castSucc := rfl
  have inj : Function.Injective q := fun i k eq => Fin.castSucc_injective _
    (p.injective ((e i).symm.trans ((congrArg Fin.castSucc eq).trans (e k))))
  obtain ⟨g,hg⟩ := endpointPerm_surjective 3
    (Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj))
  refine ⟨g,Equiv.ext ?_⟩
  have a (i : Fin 3) : endpointPerm 4 (add g) i.castSucc = p i.castSucc := by
    rw [(perm_add g).2,hg]; exact e i
  intro i
  fin_cases i
  · exact a 0
  · exact a 1
  · exact a 2
  exact (perm_add g).1.trans h.symm

theorem perm_cut {j : Sheet} (hj : Base j) {g : GroupOn 4} (h : endpointPerm 4 g 3 = 3) :
    endpointPerm 4 (add (cut g j)) = endpointPerm 4 g := by
  obtain ⟨k,e⟩ := lower _ h
  have p := cut_pure (g := g * (add k)⁻¹) (by rw [map_mul,map_inv,e,mul_inv_cancel]) j
  rw [cut_mul,← map_inv,act_add hj,cut_add hj,map_mul,map_inv] at p
  have f := mul_inv_eq_one.mp p
  rw [← e]
  apply Equiv.ext
  have a (i : Fin 3) : endpointPerm 4 (add (cut g j)) i.castSucc =
      endpointPerm 4 (add k) i.castSucc := by rw [(perm_add _).2,(perm_add k).2,f]
  intro i
  fin_cases i
  · exact a 0
  · exact a 1
  · exact a 2
  exact (perm_add _).1.trans (perm_add _).1.symm

def colors (w : Fin 4 → I) : Fin 3 → I := w ∘ Fin.castSucc

theorem add_mem {g : GroupOn 3} : add g ∈ stabilizer w ↔ g ∈ stabilizer (colors w) := by
  change (w ∘ endpointPerm 4 (add g) = w) ↔ colors w ∘ endpointPerm 3 g = colors w
  have e (i : Fin 3) : w (endpointPerm 4 (add g) i.castSucc) =
      colors w (endpointPerm 3 g i) := congrArg w ((perm_add g).2 i)
  constructor
  · exact fun h => funext fun i => (e i).symm.trans (congrFun h i.castSucc)
  intro h
  have a (i : Fin 3) := (e i).trans (congrFun h i)
  funext i
  fin_cases i
  · exact a 0
  · exact a 1
  · exact a 2
  exact congrArg w (perm_add _).1

end CatLib.Frobenius.External.Forget
