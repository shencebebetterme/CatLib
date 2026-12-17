/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:55:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketChart
public import CatLib.FusionCategory.Frobenius.ShortPattern

/-! # Pulling boundary classes across a change in packet order -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}

theorem simple_precomp {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (irr : ρ.IsIrreducible) {φ : H →* G}
    (onto : Function.Surjective φ) : Representation.IsIrreducible (ρ.comp φ) := by
  have ne : (⊥ : Subrepresentation (ρ.comp φ)) ≠ ⊤ := by
    intro e
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    symm
    apply bot_unique
    intro x hx
    exact (show x ∈ (⊥ : Subrepresentation (ρ.comp φ)) by rw [e]; exact hx)
  refine { exists_pair_ne := ⟨_,_,ne⟩,eq_bot_or_eq_top := ?_ }
  intro P
  let Q : Subrepresentation ρ := {
    toSubmodule := P.toSubmodule
    apply_mem_toSubmodule := by
      intro g v hv
      obtain ⟨k,rfl⟩ := onto g
      exact P.apply_mem_toSubmodule k hv }
  rcases eq_bot_or_eq_top Q with e|e
  · exact Or.inl (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊥ : Subrepresentation ρ) from by rw [e])
  exact Or.inr (SetLike.ext fun x => show x ∈ Q ↔ x ∈ (⊤ : Subrepresentation ρ) from by rw [e])

namespace Chord
variable {a : GroupOn n}

/-- The inverse of the braid carrying S to T identifies the coefficient groups. -/
def packetPull (e : orderedMoving r a S = orderedMoving r 1 T) :
    orderedMoving (n := n) r 1 T →* orderedMoving (n := n) r 1 S :=
  ((reorder r a⁻¹).comp (orderedMoving r (1 : GroupOn n) T).subtype).codRestrict _ fun g =>
    ((map_reorder_one a⁻¹ T).trans (moving_inverse e)).le ⟨_,g.property,rfl⟩

theorem packetPull_onto (e : orderedMoving r a S = orderedMoving r 1 T) :
    Function.Surjective (packetPull e) := by
  intro g
  obtain ⟨h,hh,eq⟩ := ((map_reorder_one a⁻¹ T).trans (moving_inverse e)).ge g.property
  exact ⟨⟨h,hh⟩,Subtype.ext eq⟩

theorem packetPull_twist (e : orderedMoving r a S = orderedMoving r 1 T)
    {u v : S} {p q : T} (uv : u < v) (pq : p < q)
    (hv : v.val ≤ n) (hq : q.val ≤ n)
    (eq : MulAut.conj a (twist (strand n) u.val (v.val-u.val)) =
      twist (strand n) p.val (q.val-p.val)) :
    packetPull e (bothEnds n r p q) = bothEnds n r u v := by
  apply Subtype.ext
  change reorder r a⁻¹ (bothEnds n r p q).val = _
  rw [both_lt pq,both_lt uv,edge_val _ _ pq,edge_val _ _ uv,reorder_one,reorder_one]
  apply congrArg (projection r (endpointPerm n).ker)
  apply Subtype.ext
  change MulAut.conj a⁻¹ (between n p.val q.val).val = (between n u.val v.val).val
  rw [between_val (show p.val < q.val from pq) hq,between_val (show u.val < v.val from uv) hv,
    ← eq,map_inv]
  exact MulEquiv.symm_apply_apply _ _

theorem packetPull_face (e : orderedMoving r a S = orderedMoving r 1 T)
    (card : S.card = T.card) (f : OrderedFace n T) :
    ∃ g : OrderedFace n S, ∀ x ∈ f.cut r, packetPull e x ∈ g.cut r := by
  let g : OrderedFace n S := ⟨a⁻¹*f.braid,f.marks,f.i,f.j,f.valid,f.size.trans card.symm,f.proper⟩
  have eq : (f.branch r).map (reorder r a⁻¹) = g.branch r := by
    rw [OrderedFace.branch,Subgroup.map_sup,map_reorder,map_reorder]
    rfl
  exact ⟨g,fun x hx => eq.le ⟨_,hx,rfl⟩⟩

theorem WindowWitness.pull_witness {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)}
    {β : cocycles₁ B} {x : S → B} (w : WindowWitness B β x)
    (ok : T ⊆ Finset.Icc 1 n) (sz : T.card = S.card)
    (e : orderedMoving r a S = orderedMoving r 1 T) :
    ∃ y, WindowWitness (pull B (packetPull e)) (restrict β (packetPull e)) y := by
  have := w.size
  let φ := packetPull e
  let C := pull B φ
  let b : cocycles₁ C := restrict β φ
  have loc (f : OrderedFace n T) : TrivialAlong b (f.cut r).subtype := by
    obtain ⟨g,hg⟩ := packetPull_face e sz.symm f
    obtain ⟨z,hz⟩ := w.localize g
    exact ⟨z,fun y => hz ⟨_,hg _ y.property⟩⟩
  have bad : H1π C b ≠ 0 := by
    intro h
    obtain ⟨z,hz⟩ := (trivialAlong_iff β φ).mpr h
    apply w.fail
    refine (H1π_eq_zero_iff β).mpr ⟨z,funext fun y => ?_⟩
    obtain ⟨t,rfl⟩ := packetPull_onto e y
    exact hz t
  choose y hy using omitted C b ok (show 5 ≤ T.card by omega) loc
  have W : WindowWitness C b y :=
    ⟨w.level,ok,by omega,simple_precomp w.irr (packetPull_onto e),loc,bad,hy⟩
  exact ⟨y,W⟩

theorem WindowWitness.pull_pattern {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)}
    [FiniteDimensional ℂ B] {β : cocycles₁ B} {x : S → B} (w : WindowWitness B β x)
    (size : S.card = 6) (dim : Module.finrank ℂ B = 6)
    (ok : T ⊆ Finset.Icc 1 n) (sz : T.card = 6)
    (e : orderedMoving r a S = orderedMoving r 1 T) : SixPattern (B.ρ.comp (packetPull e)) := by
  let : FiniteDimensional ℂ (pull B (packetPull e)) := inferInstanceAs (FiniteDimensional ℂ B)
  obtain ⟨_,W⟩ := w.pull_witness ok (sz.trans size.symm) e
  exact W.six_pattern sz dim

end Chord
end CatLib.Frobenius.External
