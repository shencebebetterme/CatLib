/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:27:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HexagonRelations

/-! # Three mutually commuting auxiliary twists for any crossing triangle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Hexagon
open ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {G : Type} [Group G]

/-- The three sides of the triangle on alternate endpoints. -/
def Auxiliary (S : Set G) (a b c : G) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S,
    Commute x b ∧ Commute x c ∧ Commute y c ∧ Commute y a ∧ Commute z a ∧ Commute z b ∧
    Commute x y ∧ Commute y z ∧ Commute z x ∧
    ¬ (Central x ∧ Central y) ∧ ¬ (Central y ∧ Central z) ∧ ¬ (Central z ∧ Central x)

theorem Auxiliary.rot {S : Set G} {a b c : G} (h : Auxiliary S a b c) : Auxiliary S b c a := by
  obtain ⟨x,hx,y,hy,z,hz,p,q,r,s,t,u,i,j,k,l,m,n⟩ := h
  exact ⟨y,hy,z,hz,x,hx,r,s,t,u,p,q,j,k,i,m,n,l⟩

theorem Auxiliary.swap {S : Set G} {a b c : G} (h : Auxiliary S a b c) : Auxiliary S b a c := by
  obtain ⟨x,hx,y,hy,z,hz,p,q,r,s,t,u,i,j,k,l,m,n⟩ := h
  exact ⟨y,hy,x,hx,z,hz,s,r,q,p,u,t,i.symm,k.symm,j.symm,
    fun h => l h.symm,fun h => n h.symm,fun h => m h.symm⟩

variable {I : Type*} {n : ℕ} {w : Fin n → I} (f : stabilizer w →* G)
local notation "F" => (fun i j => f (loop w i j))

theorem sorted {i j k l m t : ℕ}
    (ij : i < j) (jk : j < k) (kl : k < l) (lm : l < m) (mt : m < t) (tn : t ≤ n)
    (ab : ¬ Commute (F i l) (F j m)) (bc : ¬ Commute (F j m) (F k t))
    (ca : ¬ Commute (F k t) (F i l)) :
    Auxiliary (f '' intervalGenerators w) (F i l) (F j m) (F k t) := by
  have mem (p q : ℕ) (a : p ≤ q) (b : q ≤ n) : F p q ∈ f '' intervalGenerators w :=
    ⟨_,loop_mem a b,rfl⟩
  refine ⟨F k m,mem _ _ (by omega) (by omega),F i k,mem _ _ (by omega) (by omega),
    F i m,mem _ _ (by omega) (by omega),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (apart f (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  · exact (apart f (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  · exact apart f (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact (apart f (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  · exact apart f (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact apart f (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact (apart f (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  · exact (apart f (by omega) (by omega) (by omega) (by omega) (by omega)).symm
  · exact apart f (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact fun h => ab ((five f ij jk kl lm (by omega)).middle h.2 h.1)
  · exact fun h => bc ((five f ij jk (kl.trans lm) mt tn).last h.1 h.2)
  exact fun h => ca ((five f (ij.trans jk) kl lm mt tn).first h.1 h.2).symm

private theorem ordered {i j k l m t : ℕ}
    (il : i ≤ l) (jm : j ≤ m) (kt : k ≤ t) (ln : l ≤ n) (mn : m ≤ n) (tn : t ≤ n)
    (ij : i ≤ j) (jk : j ≤ k)
    (ab : ¬ Commute (F i l) (F j m)) (bc : ¬ Commute (F j m) (F k t))
    (ca : ¬ Commute (F k t) (F i l)) :
    Auxiliary (f '' intervalGenerators w) (F i l) (F j m) (F k t) := by
  have aux {a b c d : ℕ} (u : a ≤ b) (v : c ≤ d) (r : b ≤ n) (s : d ≤ n)
      (e : a ≤ c) (h : ¬ Commute (F a b) (F c d)) : a < c ∧ c < b ∧ b < d := by
    by_contra bad
    by_cases q : a = c ∧ b ≤ d
    · exact h (apart f v s u r (by omega)).symm
    exact h (apart f u r v s (by omega))
  have p := aux il jm ln mn ij ab
  have q := aux jm kt mn tn jk bc
  have r := aux il kt ln tn (ij.trans jk) (fun h => ca h.symm)
  exact sorted f p.1 q.1 r.2.1 p.2.2 q.2.2 tn ab bc ca

theorem auxiliary {a b c : G} (ha : a ∈ f '' intervalGenerators w)
    (hb : b ∈ f '' intervalGenerators w) (hc : c ∈ f '' intervalGenerators w)
    (ab : ¬ Commute a b) (bc : ¬ Commute b c) (ca : ¬ Commute c a) :
    Auxiliary (f '' intervalGenerators w) a b c := by
  have pick (x) (hx : x ∈ f '' intervalGenerators w) :
      ∃ i l : ℕ, i ≤ l ∧ l ≤ n ∧ F i l = x := by
    obtain ⟨g,⟨i,m,h,e⟩,rfl⟩ := hx
    refine ⟨i,i+m,by omega,h,congrArg f (Subtype.ext ?_)⟩
    rw [loop_val (by omega) h,Nat.add_sub_cancel_left,e]
  obtain ⟨i,l,il,ln,rfl⟩ := pick a ha
  obtain ⟨j,m,jm,mn,rfl⟩ := pick b hb
  obtain ⟨k,t,kt,tn,rfl⟩ := pick c hc
  have ba := fun h => ab (Commute.symm h)
  have cb := fun h => bc (Commute.symm h)
  have ac := fun h => ca (Commute.symm h)
  rcases le_total i j with ij|ji
  · rcases le_total j k with jk|kj
    · exact ordered f il jm kt ln mn tn ij jk ab bc ca
    rcases le_total i k with ik|ki
    · exact (ordered f il kt jm ln tn mn ik kj ac cb ba).swap.rot
    exact (ordered f kt il jm tn ln mn ki ij ca ab bc).rot
  rcases le_total i k with ik|ki
  · exact (ordered f jm il kt mn ln tn ji ik ba ac cb).swap
  rcases le_total j k with jk|kj
  · exact (ordered f jm kt il mn tn ln jk ki bc ca ab).rot.rot
  exact (ordered f kt jm il tn mn ln kj ji cb ba ac).swap.rot.rot

end CatLib.Frobenius.External.Hexagon
