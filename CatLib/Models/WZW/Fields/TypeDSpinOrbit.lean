/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 14:33:27 +08:00
-/
module

public import CatLib.Models.WZW.Fields.TypeDCube
public import CatLib.Modular.WZW.MinusculeCharacter

/-! # The sum of both half-spin characters as a sum over sign subsets -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => D n hn
local notation "L" => Fin n → ℤ
local notation "U" => spinNode hn true
local notation "V" => spinNode hn false

variable {k : ℕ} (hk : 1 ≤ k)
local notation "P" => spin hn hk

theorem spin_corner (s : Bool) :
    ((P) s).vector = (T).dynkinCoordinates.symm (corner hn s) := by
  unfold Weight.vector
  congr 1
  ext j
  simp [corner,spin,Pi.single_apply]

def spinPoint (j : Σ s, ((P) s).Orbit) : {x : L // InCube x} :=
  ⟨(T).dynkinCoordinates j.2.val, by
    obtain ⟨s,_,w,rfl⟩ := j
    apply cube_stable hn w ((P) s).vector
    rw [spin_corner, Equiv.apply_symm_apply]
    exact corner_cube hn s⟩

theorem spinPoint_bijective : Function.Bijective (spinPoint hn hk) := by
  constructor
  · rintro ⟨s,x⟩ ⟨t,y⟩ h
    have e : x.val = y.val := (T).dynkinCoordinates.injective (congrArg Subtype.val h)
    have st : s=t := by
      obtain ⟨w,hw⟩ := x.property
      obtain ⟨v,hv⟩ := y.property
      have l : (T).onLattice w ((P) s).vector = (T).onLattice v ((P) t).vector :=
        hw.trans (e.trans hv.symm)
      apply corner_separate hn (v⁻¹*w)
      rw [onLattice_mul,← spin_corner hn hk,l,← onLattice_mul,inv_mul_cancel,onLattice_one,spin_corner]
    subst t
    exact congrArg (Sigma.mk s) (Subtype.ext e)
  · rintro ⟨x,h⟩
    let z := (T).dynkinCoordinates.symm x
    obtain ⟨w,hd,_⟩ := (T).dominant_representative z
    have hz : (T).dynkinCoordinates z = x := Equiv.apply_symm_apply _ _
    obtain ⟨s,hs⟩ := cube_dominant hn (cube_stable hn w z (by rwa [hz])) hd
    have e : (T).onLattice w z = ((P) s).vector :=
      ((T).dynkinCoordinates.eq_symm_apply.mpr hs).trans (spin_corner hn hk s).symm
    have g : ((P) s).translate w⁻¹ = z := by
      change (T).onLattice w⁻¹ ((P) s).vector = _
      rw [← e,← onLattice_mul,inv_mul_cancel,onLattice_one]
    exact ⟨⟨s,⟨z,w⁻¹,g⟩⟩,Subtype.ext hz⟩

def spinEquiv : Finset (Fin n) ≃ Σ s, ((P) s).Orbit :=
  (Equiv.ofBijective (fun u => (⟨cube hn u,(cube_iff hn _).mpr ⟨u,rfl⟩⟩ :
    {x : L // InCube x})) (by
      refine ⟨fun x y e => cube_inj hn (congrArg Subtype.val e),?_⟩
      rintro ⟨x,hx⟩
      obtain ⟨s,rfl⟩ := (cube_iff hn x).mp hx
      exact ⟨s,rfl⟩)).trans (Equiv.ofBijective _ (spinPoint_bijective hn hk)).symm

theorem spin_sum (b : Weight (T) k) :
    ∑ s : Bool, (T).character k ((P) s).val b =
      ∑ u : Finset (Fin n), (T).phase k b ((T).dynkinCoordinates.symm (cube hn u)) := by
  let inst (s : Bool) : Fintype ((P) s).Orbit := ((P) s).orbitFintype
  let f (j : Σ s, ((P) s).Orbit) := (T).phase k b j.2.val
  calc
    _ = ∑ j, f j := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun s _ => ?_
      let a := (P) s
      let ha := spin_minuscule hn hk s
      let : Fintype (a.minusculeModule ha).Index := a.orbitFintype
      rw [← (T).character_of_weights k (a.minusculeModule ha).p a (a.minuscule_hasWeylCharacter ha)]
      refine sum_congr rfl fun i _ => ?_
      change (T).phase k b ((T).dynkinCoordinates.symm ((T).dynkinCoordinates i.val)) = _
      rw [Equiv.symm_apply_apply]
    _ = _ := by
      symm
      refine Fintype.sum_equiv (spinEquiv hn hk) _ _ fun u => ?_
      have e : (T).dynkinCoordinates (spinEquiv hn hk u).2.val = cube hn u :=
        congrArg Subtype.val ((Equiv.ofBijective _ (spinPoint_bijective hn hk)).apply_symm_apply
          ⟨cube hn u,(cube_iff hn _).mpr ⟨u,rfl⟩⟩)
      rw [← e,Equiv.symm_apply_apply]

end CatLib.WZW.TypeD
