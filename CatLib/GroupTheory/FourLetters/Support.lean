/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 12:59:31 +08:00
-/
module

public import CatLib.GroupTheory.FourLetters.Klein

/-! # The unique nontrivial normal abelian support on four letters -/

@[expose] public section
noncomputable section
namespace CatLib.FourLetters
open Equiv
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

structure Frame (G : Type) [Group G] where
  f : G →* S
  inj : Function.Injective f
  x : G
  y : G
  c : G
  fx : f x = X
  fy : f y = Y
  fc : f c = C
  size : Nat.card G = 12 ∨ Nat.card G = 24

def symm : Frame S := ⟨MonoidHom.id S,Function.injective_id,X,Y,C,rfl,rfl,rfl,.inr cardS⟩
def alt : Frame A := ⟨A.subtype,Subtype.val_injective,⟨_,xA⟩,⟨_,yA⟩,⟨_,cA⟩,
  rfl,rfl,rfl,.inl cardA⟩

namespace Frame
open scoped IsMulCommutative
variable {G : Type} [Group G] (d : Frame G)

def H := V.comap d.f
instance : d.H.Normal := inferInstanceAs (V.comap d.f).Normal

theorem mem_iff (g : G) : g ∈ d.H ↔ g=1 ∨ g=d.x ∨ g=d.y ∨ g=d.x*d.y := by
  change d.f g ∈ V ↔ _
  rw [mem,← d.fx,← d.fy,← map_mul,← map_one d.f]
  simp only [d.inj.eq_iff]

theorem hx : d.x ∈ d.H := (d.mem_iff _).mpr (.inr (.inl rfl))
theorem hy : d.y ∈ d.H := (d.mem_iff _).mpr (.inr (.inr (.inl rfl)))

instance : IsMulCommutative d.H := by
  refine ⟨⟨fun u v => Subtype.ext (d.inj ?_)⟩⟩
  simp only [Subgroup.coe_mul,map_mul]
  exact commute u.property v.property

theorem lift {g : S} (e : g ∈ V) : ∃ h : d.H, d.f h = g := by
  rcases (mem _).mp e with rfl|rfl|rfl|rfl
  · exact ⟨1,map_one _⟩
  · exact ⟨⟨_,d.hx⟩,d.fx⟩
  · exact ⟨⟨_,d.hy⟩,d.fy⟩
  · exact ⟨⟨_,d.H.mul_mem d.hx d.hy⟩,(map_mul d.f d.x d.y).trans (by rw [d.fx,d.fy])⟩

theorem moves (i : Fin 4) : ∃ g : d.H, d.f g 0 = i := by
  obtain ⟨g,h,e⟩ := trans i
  obtain ⟨a,rfl⟩ := d.lift h
  exact ⟨a,e⟩

theorem free {g : d.H} (e : d.f g 0 = 0) : g=1 :=
  Subtype.ext (d.inj ((fixes g.property e).trans (map_one _).symm))

theorem card : Nat.card d.H = 4 := by
  have b : Function.Bijective (fun g : d.H => d.f g 0) := by
    refine ⟨fun g h e => inv_mul_eq_one.mp (d.free ?_),d.moves⟩
    simp only [Subgroup.coe_mul,Subgroup.coe_inv,map_mul,map_inv,Perm.mul_apply]
    rw [← show d.f g 0 = d.f h 0 from e]
    simp
  exact (Nat.card_congr (Equiv.ofBijective _ b)).trans (Nat.card_fin _)

theorem complement : ∃ L : Subgroup G, L.IsComplement' d.H := by
  let : MulAction G (Fin 4) := MulAction.compHom _ d.f
  refine ⟨_,(Subgroup.isComplement'_stabilizer (H := d.H) 0
    (fun h => d.free) (fun g => ?_)).symm⟩
  obtain ⟨a,t⟩ := d.moves (d.f g 0)
  refine ⟨a⁻¹,?_⟩
  change d.f (a.val⁻¹) (d.f g 0) = 0
  rw [map_inv,← t]
  simp

theorem centralizer {a : G} (e : ∀ g ∈ d.H, a*g=g*a) : a ∈ d.H := by
  apply central
  intro x hx
  obtain ⟨b,rfl⟩ := d.lift hx
  rw [← map_mul,← map_mul,e b b.property]

theorem minimal (K : Subgroup G) [n : K.Normal] (ne : K ≠ ⊥) : d.H ≤ K := by
  have nd : ¬ Disjoint K d.H := by
    intro h
    obtain ⟨x,hx,b⟩ := (Subgroup.bot_or_exists_ne_one K).resolve_left ne
    exact b (Subgroup.disjoint_def.mp h hx (d.centralizer fun y hy =>
      (Subgroup.commute_of_normal_of_disjoint K d.H n inferInstance h x y hx hy).eq))
  rw [Subgroup.disjoint_def] at nd
  push Not at nd
  obtain ⟨g,hg,a,b⟩ := nd
  have step {s t : G} (h : MulAut.conj C (d.f s) = d.f t) (v : s ∈ K) : t ∈ K := by
    have p : d.c*s*d.c⁻¹=t := d.inj (by rw [map_mul,map_mul,map_inv,d.fc]; exact h)
    exact p ▸ n.conj_mem s v d.c
  have l : d.x ∈ K → d.y ∈ K := step (by rw [d.fx,d.fy]; exact cx)
  have r : d.y ∈ K → d.x*d.y ∈ K := step (by rw [map_mul,d.fx,d.fy]; exact cy)
  have q : d.x*d.y ∈ K → d.x ∈ K := step (by rw [map_mul,d.fx,d.fy]; exact cz)
  have hx : d.x ∈ K := by
    rcases (d.mem_iff g).mp a with e|rfl|rfl|rfl
    · exact (b e).elim
    · exact hg
    · exact q (r hg)
    · exact q hg
  intro u hu
  rcases (d.mem_iff u).mp hu with rfl|rfl|rfl|rfl
  · exact K.one_mem
  · exact hx
  · exact l hx
  · exact r (l hx)

theorem unique (K : Subgroup G) [K.Normal] [IsMulCommutative K] (ne : K ≠ ⊥) :
    K = d.H := by
  have sub := d.minimal K ne
  refine le_antisymm (fun x hx => d.centralizer fun y hy => ?_) sub
  exact congrArg Subtype.val (mul_comm (⟨x,hx⟩ : K) ⟨y,sub hy⟩)

end Frame
end CatLib.FourLetters