/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:28:42 +08:00
-/
module

public import CatLib.Modular.WZW.MinusculeSummand
public import CatLib.Modular.WZW.ClosedSummand
public import CatLib.HopfAlgebra.Quantum.WeightWord

/-! # Highest tensors along a minuscule path

A weight with just one negative coordinate on a minuscule orbit has
only one outgoing raising arrow. If the desired tensor degree vanishes
at that node, the corresponding vector on the left has coordinate one.
Lower it once and scale by the negative inverse torus coefficient.
The reverse raising then cancels the preceding right-hand arrow.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open DynkinType QuantumGroup QuantumGroup.Lusztig WeightModule
open MinusculeOrbit TensorProduct
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
variable {t : DynkinType} {k : ℕ}
local notation "I" => Fin t.rank
local notation "L" => Fin t.rank → ℤ
local notation "D" => t.quantumDatum k

/-- A single chain in a minuscule weight diagram, traversed upwards.
The tensor target degree must vanish at every traversed node. -/
inductive MinusculePath (t : DynkinType) (μ : Fin t.rank → ℤ) : (Fin t.rank → ℤ) → Prop
  | top {z} (h : ∀ i, z i ≠ -1) : MinusculePath t μ z
  | up {z z'} (i : Fin t.rank) (hm : μ i = 0)
      (hi : z i = -1) (hu : ∀ j, z j = -1 → j = i)
      (he : z' = z + t.cartan i) (hs : ∀ j, z' j = -1 → z j = 0)
      (rest : MinusculePath t μ z') : MinusculePath t μ z

namespace MinusculePath
variable {a b : Weight t k} (hb : b.IsMinuscule)
local notation "A" => a.alcoveModule
local notation "M" => b.minusculeModule hb
local notation "U" => WeightModule.tensor (A) (M)

/-- The current left vector is killed by all raisings except possibly
at coordinates one of the right-hand orbit point. At every possible
next step its raised vectors are killed by the required lowering. -/
structure Left (a : Weight t k) (μ z : Fin t.rank → ℤ) (x : a.alcoveModule.obj.V) : Prop where
  proj : a.alcoveModule.p.proj (μ - z) x = x
  killed : ∀ i, z i ≠ 1 → ∀ n > 0, a.alcoveModule.obj.ρ (dp (t.quantumDatum k) .pos i n) x = 0
  cross : ∀ i, z i = -1 → μ i = 0 → ∀ j n, 0 < n →
    a.alcoveModule.obj.ρ (dp (t.quantumDatum k) .neg i 1)
      (a.alcoveModule.obj.ρ (dp (t.quantumDatum k) .pos j n) x) = 0

namespace Left
variable {μ z z' : Fin t.rank → ℤ} {x : a.alcoveModule.obj.V} {i : Fin t.rank}

theorem top (a : Weight t k) (z : L) : Left a (a.degree + z) z a.alcoveVector := by
  refine ⟨by rw [add_sub_cancel_right]; exact a.alcoveVector_highest.proj,
    fun i _ => a.alcoveVector_highest.killed i, ?_⟩
  intro _ _ _ j n hn
  rw [a.alcoveVector_highest.killed j n hn,map_zero]

theorem next (h : Left a μ z x)
    (hm : μ i = 0 ∨ x = a.alcoveVector ∧ μ = a.degree + z ∧ 0 < a.val i) (hi : z i = -1)
    (he : z' = z + t.cartan i) (hs : ∀ j, z' j = -1 → z j = 0) :
    ∃ y, Left a μ z' y ∧ ∀ j n, 0 < n → (A).obj.ρ (dp (D) .pos j n) y =
      if j = i ∧ n = 1 then -weight ((D).param i) (-1) • x else 0 := by
  obtain ⟨m,dm,hp,hq⟩ : ∃ m : ℕ, (μ-z) i = (m : ℤ) ∧ 0 < m ∧
      quantumInteger ℂ ((D).param i) m ≠ 0 := by
    rcases hm with hm|⟨_,hm,hp⟩
    · exact ⟨1,by simp [hm,hi],by decide,by rw [Nat.cast_one,quantumInteger_one]; exact one_ne_zero⟩
    refine ⟨a.val i,by rw [hm,add_sub_cancel_right]; rfl,hp,?_⟩
    have hn := a.coord_factorial_ne_zero i
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [hl] at hn ⊢
    exact right_ne_zero_of_mul ((quantumFactorial_succ _ _).trans_ne hn)
  have hc (j n) (hn : 0 < n) : (A).obj.ρ (dp (D) .neg i 1) ((A).obj.ρ (dp (D) .pos j n) x) = 0 := by
    rcases hm with hm|⟨rfl,_⟩
    · exact h.cross i hi hm j n hn
    rw [a.alcoveVector_highest.killed _ _ hn,map_zero]
  let c := -weight ((D).param i) (-1)
  let y := (c / quantumInteger ℂ ((D).param i) m) • (A).obj.ρ (dp (D) .neg i 1) x
  have hz : z' i = 1 := by rw [he,Pi.add_apply,hi,t.cartan_diag]; decide
  have hx : (A).HighestAt i (μ-z) x :=
    ⟨a.alcoveModule_integral _ _ h.proj,h.killed i (by omega)⟩
  have raise (j : I) (n : ℕ) (hn : 0 < n) : (A).obj.ρ (dp (D) .pos j n) y =
      if j = i ∧ n = 1 then c • x else 0 := by
    dsimp only [y]
    rw [map_smul]
    by_cases hj : j = i
    · subst j
      by_cases e : n = 1
      · subst n
        rw [hx.raise dm (r := 1) (t := 1) hp le_rfl, choose_one,
          Nat.sub_add_cancel hp,Nat.sub_self,dp_zero,map_one,Module.End.one_apply,
          smul_smul,div_mul_cancel₀ _ hq,ite_eq_left ⟨rfl,rfl⟩]
      rw [hx.raise_past (by omega),smul_zero,ite_eq_right (by simp [e])]
    rw [← Module.End.mul_apply,← map_mul,dp_cross (D) hj,map_mul,Module.End.mul_apply,
      hc j n hn,smul_zero,ite_eq_right (fun h => hj h.1)]
  refine ⟨y,⟨?_,?_,?_⟩,raise⟩
  · have hd : μ - z' = μ - z + displacement (D) .neg i 1 := by
      ext j
      rw [he]
      simp [displacement_neg]
      abel
    dsimp only [y]
    rw [hd,map_smul,(A).proj_dp_of_proj h.proj]
  · intro j hj n hn
    rw [raise _ _ hn,ite_eq_right (show ¬ (j = i ∧ n = 1) from fun h => hj (h.1.symm ▸ hz))]
  intro j hj hm' l n hn
  have h₀ := hs j hj
  have hj' : (A).HighestAt j (μ-z) x :=
    ⟨a.alcoveModule_integral _ _ h.proj,h.killed j (by omega)⟩
  rw [raise _ _ hn]
  split
  · rw [map_smul,hj'.lower_zero (m := 0) (by simp [hm',h₀]) 1 (by decide),smul_zero]
  · rw [map_zero]

end Left

variable {μ : Fin t.rank → ℤ} {u : b.Orbit} {x : a.alcoveModule.obj.V}
local notation "Z" => t.dynkinCoordinates u.val

theorem right_zero (u : b.Orbit) (i : I) (n : ℕ) (hn : 1 < n) :
    (M).obj.ρ (dp (D) .pos i n) ((M).p.basis u) = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  change ((b.minusculeOrbit hb).representation (D)).ρ _ _ = _
  rw [add_comm,(b.minusculeOrbit hb).dp_higher,LinearMap.zero_apply]

theorem right_raise (u : b.Orbit) (i : I) (n : ℕ) (hn : 0 < n) :
    (M).obj.ρ (dp (D) .pos i n) ((M).p.basis u) =
      if t.dynkinCoordinates u.val i = -1 ∧ n = 1 then (M).p.basis (b.orbitReflect i u) else 0 := by
  by_cases e : n = 1
  · subst n
    simp only [and_true]
    exact (b.minusculeOrbit hb).dp_one_basis (D) .pos i u
  rw [right_zero hb u i n (by omega),ite_eq_right (by simp [e])]

theorem term_proj (h : Left a μ (Z) x) :
    (U).p.proj μ (x ⊗ₜ[ℂ] (M).p.basis u) = x ⊗ₜ[ℂ] (M).p.basis u := by
  have hr : (M).p.proj (Z) ((M).p.basis u) = (M).p.basis u :=
    by rw [WeightBasis.proj_basis,ite_eq_left (show (M).p.degree u = (Z) from rfl)]
  simpa only [sub_add_cancel] using proj_tmul (A) (M) h.proj hr

theorem term_raise (h : Left a μ (Z) x)
    (hh : ∀ i n, 1 < n → (A).obj.ρ (dp (D) .pos i n) x = 0)
    (i : I) (n : ℕ) (hn : 0 < n) :
    (U).obj.ρ (dp (D) .pos i n) (x ⊗ₜ[ℂ] (M).p.basis u) =
      weight ((D).param i) ((Z) i) • ((A).obj.ρ (dp (D) .pos i n) x ⊗ₜ[ℂ] (M).p.basis u) +
      x ⊗ₜ[ℂ] (M).obj.ρ (dp (D) .pos i n) ((M).p.basis u) := by
  change (FiniteModuleRep.tensor (A).obj (M).obj).ρ _ _ = _
  by_cases he : n = 1
  · subst n
    have hw : HasWeight (D) (M).obj (Z) ((M).p.basis u) := (b.minusculeOrbit hb).toral_basis (D) u
    rw [step_tensor (D) .pos i ((A).hasWeight_of_proj h.proj) hw,
      leftExp,rightExp,weight_zero,one_smul]
  rw [hh _ n (by omega),right_zero hb u i n (by omega),zero_tmul,tmul_zero,smul_zero,zero_add]
  by_cases hi : (Z) i = 1
  · refine kills_tensor (D) .pos i (hh i) (r := 0) ?_ (by omega)
    intro m hm
    rw [right_raise hb u i _ hm,ite_eq_right (by omega)]
  exact kills_tensor (D) .pos i (h.killed i hi) (right_zero hb u i) (by omega)

end MinusculePath
end CatLib.WZW
