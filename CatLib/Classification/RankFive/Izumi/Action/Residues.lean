/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:24:33 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Action.SingleBlock
public import CatLib.Classification.RankFive.Izumi.Action.Faces
public import CatLib.Models.IzumiXu.Galois.Parameters

/-! # The two commuting tests on multiplicity space

A diagonal generator separates residues. The translation generator then
identifies the three two-dimensional diagonal blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.IzumiXu.Action
open Matrix FusionMultiplicity FusionMultiplicity.Rules
open scoped Classical Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

def shift (g : Label) (i : Fin 6) : Fin 6 := ⟨translate i.val g.val,by unfold translate; omega⟩

theorem shift_injective : ∀ g, Function.Injective (shift g) := by
  unfold Function.Injective
  decide

theorem shift_zero : ∀ (r : Fin 3) (a : Fin 2), shift r.castSucc (slot 0 a) = slot r a := by decide
@[simp] theorem copy_shift : ∀ g i, copy (shift g i) = copy i := by decide
theorem shift_residue : ∀ g i j, residue (shift g i) = residue (shift g j) ↔
    residue i = residue j := by decide

private theorem wave_inj : Function.Injective (fun r : Fin 3 => wave (2*r.val)) := by
  have a : omega ≠ 1 := by
    intro h
    have e := omega_square
    rw [h] at e
    norm_num at e
  have b : (-1-omega) ≠ 1 := by
    intro h
    have t : omega = -2 := by linear_combination -h
    have e := omega_square
    rw [t] at e
    norm_num at e
  intro r s
  fin_cases r <;> fin_cases s <;>
    norm_num [wave,omega_square,Galois.omega_ne,Ne.symm Galois.omega_ne,
      a,Ne.symm a,b,Ne.symm b]

theorem wave_residue (i : Fin 6) :
    wave (2*i.val) = wave (2*(residue i).val) := by
  have h : ∀ i, (2*i.val)%3 = (2*(residue i).val)%3 := by decide
  simp [wave,h i]

variable {u : Gauge} {A : Matrix (Fin 6) (Fin 6) ℂ} (s : SingleBlock u A)

include s

theorem SingleBlock.diagonal (h : Fixes u) {i j : Fin 6} (ne : residue i ≠ residue j) :
    A i j = 0 := by
  have h1 : (1 : Label) ≠ 3 := by decide
  have t := (s.gXX h1 i j).mp (h.equation ..)
  simp [face_gXX h1,mul_ite,ite_mul,wave_residue] at t
  by_contra nz
  exact ne (wave_inj (mul_right_cancel₀ nz (t.symm.trans (mul_comm _ _))))

theorem SingleBlock.translation (h : Fixes u) {g : Label} (hg : g ≠ 3) (i j : Fin 6) :
    A (shift g i) (shift g j) = A i j := by
  have t := (s.XgX hg (shift g i) j).mp (h.equation ..)
  have e (p q : Fin 6) : p.val = translate q.val g.val ↔ p = shift g q := by
    change p.val = (shift g q).val ↔ _
    exact Fin.val_inj
  simpa [face_XgX hg,e,(shift_injective g).eq_iff] using t

theorem SingleBlock.exists_block (h : Fixes u) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, A = block U := by
  refine ⟨Matrix.of fun a b => A (slot 0 a) (slot 0 b),?_⟩
  ext i j
  simp only [block,Matrix.of_apply]
  split
  · next e =>
      have m : (residue i).castSucc ≠ (3 : Label) :=
        (by decide : ∀ r : Fin 3, r.castSucc ≠ (3 : Label)) _
      have t := s.translation h m (slot 0 (copy i)) (slot 0 (copy j))
      rwa [shift_zero,shift_zero,slot_surj,e,slot_surj] at t
  · next e => exact s.diagonal h e

end CatLib.IzumiXu.Action
