/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:54:53 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonProducts
public import CatLib.FusionCategory.Frobenius.FourReflections

/-! # Integrality on any pentagon of rank-one interval twists -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate.PentagonWalk
open Module External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

theorem products (f : Index → (End ℂ V)ˣ) (h : ∀ i, Commute (f i) (f (i+2)))
    (p : Hexagon.Five (f 0) (f 1) (f 2) (f 3) (f 4))
    (a : ∀ i, ReflectionData (f i)) (two : Tests (Set.range fun i => (f i).val) 2)
    (n : ℕ) : Tests (Set.range fun i => (f i).val) n := by
  let F (i : Index) := (a i).X
  have r (i) : RankOneOrZero (F i) := (a i).rank
  have far (i) : Commute (F i) (F (i+2)) := (a i).commute _ (h i)
  have u : Shift (Set.range fun i => (f i).val) (Set.range F) := by
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨i,rfl⟩,_,(a i).integral,(a i).eq⟩
  have v : Shift (Set.range F) (Set.range fun i => (f i).val) := by
    rintro _ ⟨i,rfl⟩
    refine ⟨_,⟨i,rfl⟩,-(a i).c,(a i).integral.neg,?_⟩
    dsimp only
    rw [(a i).eq,neg_smul,add_neg_cancel_right]
  have pairs := v.tests two
  have short := four F far r pairs
  apply u.tests
  apply all F far r pairs _ n
  have key (x : ¬ Commute (F 0) (F 1)) (y : ¬ Commute (F 1) (F 2))
      (z : ¬ Commute (F 2) (F 3)) :=
    both (a 0) (a 1) (a 2) (a 3) (a 4) p short (Set.mem_range_self 0) (Set.mem_range_self 1)
      (Set.mem_range_self 2) (Set.mem_range_self 3) (Set.mem_range_self 4)
      (far 3).symm (far 2) x y z
  intro t chain
  cases t
  · change [0,4,3,2,1,0].IsChain (fun i j => ¬ Commute (F i) (F j)) at chain
    simp only [List.isChain_cons_cons] at chain
    obtain ⟨_,_,z,y,x,_⟩ := chain
    have b := (key (fun e => x e.symm) (fun e => y e.symm) (fun e => z e.symm)).2
    change IsIntegral ℤ (tr (F 0 * (F 4 * (F 3 * (F 2 * F 1)))))
    rw [LinearMap.trace_mul_comm]
    simpa only [F,mul_assoc] using b
  change [0,1,2,3,4,0].IsChain (fun i j => ¬ Commute (F i) (F j)) at chain
  simp only [List.isChain_cons_cons] at chain
  obtain ⟨x,y,z,_⟩ := chain
  change IsIntegral ℤ (tr (F 0 * (F 1 * (F 2 * (F 3 * F 4)))))
  simpa only [F,mul_assoc] using (key x y z).1

end CatLib.Frobenius.RankOneUpdate.PentagonWalk

namespace CatLib.Frobenius.External.Hexagon
open Module ArtinBraid Sphere ColoredBraid RankOneUpdate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
    {i j k l m : ℕ}

def diagonals (w : Fin n → I) (i j k l m : ℕ) : Fin 5 → stabilizer w :=
  ![loop w i k,loop w j l,loop w k m,loop w i l,loop w j m]

theorem reflection_data (g : stabilizer w) (q : QuasiUnipotent ρ g)
    (r : ScalarPlusRankOne (ρ g)) : Nonempty (ReflectionData (ρ.toHomUnits g)) := by
  obtain ⟨c,m,u,φ,hm,hc,e⟩ := r
  refine ⟨c,φ.smulRight u,⟨u,φ,rfl⟩,e.trans (add_comm _ _),?_,?_,?_,q.inv.trace⟩
  · exact fun h => zero_ne_one ((zero_pow hm.ne').symm.trans (h ▸ hc))
  · exact IsIntegral.of_pow hm (by rw [hc]; exact isIntegral_one)
  exact IsIntegral.of_pow hm (by rw [inv_pow,hc,inv_one]; exact isIntegral_one)

theorem pentagon_traces (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (ij : i < j) (jk : j < k) (kl : k < l) (lm : l < m) (mn : m ≤ n)
    (rank : ∀ g ∈ Set.range (diagonals w i j k l m), ScalarPlusRankOne (ρ g))
    (s : List (stabilizer w)) (hs : ∀ g ∈ s, g ∈ Set.range (diagonals w i j k l m)) :
    IsIntegral ℤ (LinearMap.trace ℂ V (ρ s.prod)) := by
  let d := diagonals w i j k l m
  let f := ρ.toHomUnits ∘ d
  have gen (t : Fin 5) : d t ∈ intervalGenerators w := by
    fin_cases t <;> simp [d,diagonals] <;> exact loop_mem (by omega) (by omega)
  have r (t : Fin 5) := (reflection_data ρ (d t)
    (q _ (intervalGenerators_twist w (gen t))) (rank _ ⟨t,rfl⟩)).some
  have p := five ρ.toHomUnits ij jk kl lm mn
  have far (t : Fin 5) : Commute (f t) (f (t+2)) := by
    fin_cases t
    · exact p.ac
    · exact p.db.symm
    · exact (apart ρ.toHomUnits (i := j) (j := m) (k := k) (l := m)
        (by omega) mn (by omega) mn (by omega)).symm
    · exact apart ρ.toHomUnits (i := i) (j := l) (k := i) (l := k)
        (by omega) (by omega) (by omega) (by omega) (by omega)
    exact p.be.symm
  have two : Tests (Set.range fun t => (f t).val) 2 := by
    intro l hl len
    apply interval_two ρ q l _ len
    intro X h
    obtain ⟨t,rfl⟩ := hl X h
    exact ⟨d t,gen t,rfl⟩
  rw [map_list_prod]
  apply PentagonWalk.products f far p r two _ _ _ le_rfl
  intro X hx
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hx
  obtain ⟨t,rfl⟩ := hs g hg
  exact ⟨t,rfl⟩

end CatLib.Frobenius.External.Hexagon
