/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:10:42 +08:00
-/
module

public import CatLib.Modular.WZW.HighestTranslation
public import CatLib.Modular.WZW.TypeE8Early

/-! # Translation of E₈ adjoint shifts

A shift occurring at a smaller source label remains available at every
larger source where the left tensor factor is in the alcove.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE8
open DynkinType QuantumGroup QuantumGroup.Lusztig CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k l : ℕ}

theorem upward_occurs (hk : 2 ≤ k) (a b c : Weight .E₈ k) (x : Weight .E₈ (k+1))
    (j : Fin 120) (le : b.val ≤ a.val) (hc : c.degree = b.degree + eps j)
    (hx : x.degree = a.degree + eps j)
    (h : Nonempty (Retract c.integrableModule
      (b.integrableModule ⊗ (adjoint hk).integrableModule))) :
    ∃ w, GradedHighest x.val (a.integrableModule ⊗ (adjoint hk).integrableModule).obj w := by
  obtain ⟨r⟩ := h
  have hn : r.i.hom.val.hom.hom c.alcoveVector ≠ 0 := by
    intro hz
    have e : r.r.hom.val.hom.hom (r.i.hom.val.hom.hom c.alcoveVector) = c.alcoveVector :=
      congrArg (fun f : c.integrableModule ⟶ c.integrableModule =>
        f.hom.val.hom.hom c.alcoveVector) r.retract
    rw [hz,map_zero] at e
    exact c.alcoveVector_highest.ne_zero e.symm
  exact Weight.highest_translate (Y := (adjoint hk).alcoveModule) (m := c.val) (n := x.val)
    le (by change x.degree - a.degree = c.degree - b.degree; rw [hx,hc]; abel)
    (c.alcoveVector_highest.map r.i.hom hn)

theorem nine_occurs (hk : 2 ≤ k) (a : Weight .E₈ k) (x : Weight .E₈ l)
    (h : x.degree = a.degree + eps 9) :
    ∃ w, GradedHighest x.val (a.integrableModule ⊗ (adjoint hk).integrableModule).obj w := by
  let b : Weight .E₈ k := ⟨Pi.single 0 1,by
    simpa [level_eq,Pi.single_apply] using hk⟩
  let c : Weight .E₈ 3 := ⟨Pi.single 1 1,by decide⟩
  have hc : c.degree = b.degree + eps 9 := by
    ext i
    change Fin 8 at i
    fin_cases i <;> rfl
  have hj : 9 ∈ newIndices b := by
    rw [mem_newIndices]
    simp [b]
  have le : b.val ≤ a.val := by
    have he : (x.val 0 : ℤ) = (a.val 0 : ℤ) + eps 9 0 := congrFun h 0
    rw [show eps 9 0 = -1 by decide] at he
    intro i
    change Fin 8 at i
    fin_cases i <;> simp [b]
    omega
  obtain ⟨w,hw⟩ := early_occurs hk b c 9 hc hj (Or.inr rfl)
  exact Weight.highest_translate (Y := (adjoint hk).alcoveModule) (m := c.val) (n := x.val)
    le (by change x.degree - a.degree = c.degree - b.degree; rw [h,hc]; abel) hw

end CatLib.WZW.TypeE8
