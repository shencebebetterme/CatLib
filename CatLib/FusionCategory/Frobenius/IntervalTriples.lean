/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:08:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TriangleTrace
public import CatLib.FusionCategory.Frobenius.FourReflections

/-! # Triple traces of interval reflections in arbitrary rank -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Hexagon
open Module RankOneUpdate ArtinBraid Sphere ColoredBraid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I : Type*} {n : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    (f : stabilizer w →* (End ℂ V)ˣ) {A B C : End ℂ V}
local notation "F" => (fun i j => f (loop w i j))

private theorem ordered_flip {i j k l m t : ℕ}
    (il : i ≤ l) (jm : j ≤ m) (kt : k ≤ t) (ln : l ≤ n) (mn : m ≤ n) (tn : t ≤ n)
    (ij : i ≤ j) (jk : j ≤ k)
    (a : Lift (F i l) A) (b : Lift (F j m) B) (c : Lift (F k t) C) :
    Flip A B C := by
  by_cases ab : Commute (F i l) (F j m)
  · exact Flip.comm (a.both b ab)
  by_cases bc : Commute (F j m) (F k t)
  · exact (Flip.comm (C := A) (b.both c bc)).rot.rot
  by_cases ca : Commute (F k t) (F i l)
  · exact (Flip.comm (C := B) (c.both a ca)).rot
  have aux {a b c d : ℕ} (u : a ≤ b) (v : c ≤ d) (r : b ≤ n) (s : d ≤ n)
      (e : a ≤ c) (h : ¬ Commute (F a b) (F c d)) : a < c ∧ c < b ∧ b < d := by
    by_contra bad
    by_cases q : a = c ∧ b ≤ d
    · exact h (apart f v s u r (by omega)).symm
    exact h (apart f u r v s (by omega))
  have p := aux il jm ln mn ij ab
  have q := aux jm kt mn tn jk bc
  have r := aux il kt ln tn (ij.trans jk) (fun h => ca h.symm)
  apply flip_pentagon a b c (five f p.1 q.1 r.2.1 p.2.2 mn)
  · exact (apart f jm mn (by omega) mn (by omega)).symm
  · exact apart f il ln (by omega) (by omega) (by omega)
  · exact (apart f kt tn (by omega) mn (by omega)).symm
  exact apart f (by omega) (by omega) kt tn (by omega)

theorem interval_flip {a b c : (End ℂ V)ˣ} (ha : a ∈ f '' intervalGenerators w)
    (hb : b ∈ f '' intervalGenerators w) (hc : c ∈ f '' intervalGenerators w)
    (u : Lift a A) (v : Lift b B) (z : Lift c C) : Flip A B C := by
  have pick (x) (hx : x ∈ f '' intervalGenerators w) :
      ∃ i l : ℕ, i ≤ l ∧ l ≤ n ∧ F i l = x := by
    obtain ⟨g,⟨i,m,h,e⟩,rfl⟩ := hx
    refine ⟨i,i+m,by omega,h,congrArg f (Subtype.ext ?_)⟩
    rw [loop_val (by omega) h,Nat.add_sub_cancel_left,e]
  obtain ⟨i,l,il,ln,rfl⟩ := pick a ha
  obtain ⟨j,m,jm,mn,rfl⟩ := pick b hb
  obtain ⟨k,t,kt,tn,rfl⟩ := pick c hc
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact ordered_flip f il jm kt ln mn tn ij jk u v z
    rcases le_total i k with ik|ki
    · exact (ordered_flip f il kt jm ln tn mn ik kj u z v).swap.rot
    exact (ordered_flip f kt il jm tn ln mn ki ij z u v).rot
  rcases le_total i k with ik|ki
  · exact (ordered_flip f jm il kt mn ln tn ji ik v u z).swap
  rcases le_total j k with jk|kj
  · exact (ordered_flip f jm kt il mn tn ln jk ki v z u).rot.rot
  exact (ordered_flip f kt jm il tn mn ln kj ji z v u).swap.rot.rot

variable [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

theorem interval_triples (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    {s : Set (stabilizer w)} (sub : s ⊆ intervalGenerators w)
    (rank : ∀ g ∈ s, ScalarPlusRankOne (ρ g)) : Tests (ρ '' s) 3 := by
  have two : Tests (ρ '' s) 2 := by
    intro l hl len
    exact interval_two ρ q l (fun X hx => Set.image_mono sub (hl X hx)) len
  have d := (from_deviations _).tests two
  apply (to_deviations (S := ρ '' s) (by rintro _ ⟨g,hg,rfl⟩; exact rank _ hg)).tests
  intro l hl len
  by_cases small : l.length ≤ 2
  · exact d l hl small
  obtain ⟨X,Y,Z,rfl⟩ : ∃ X Y Z, l = [X,Y,Z] := by
    rcases l with _|⟨X,_|⟨Y,_|⟨Z,_|⟨W,l⟩⟩⟩⟩ <;> simp_all
    omega
  rw [List.prod_cons,List.prod_cons,List.prod_singleton]
  refine Flip.integral ?_ deviations_rank d (hl _ (by simp)) (hl _ (by simp)) (hl _ (by simp))
  have pick (H) (h : H ∈ deviations (ρ '' s)) :
      ∃ g ∈ ρ.toHomUnits '' intervalGenerators w, Lift g H := by
    obtain ⟨r,_,⟨g,hg,rfl⟩,c,_,e⟩ := h
    exact ⟨_,⟨g,sub hg,rfl⟩,r,c,e⟩
  obtain ⟨a,ha,u⟩ := pick X (hl _ (by simp))
  obtain ⟨b,hb,v⟩ := pick Y (hl _ (by simp))
  obtain ⟨c,hc,z⟩ := pick Z (hl _ (by simp))
  exact interval_flip _ ha hb hc u v z

end CatLib.Frobenius.External.Hexagon
