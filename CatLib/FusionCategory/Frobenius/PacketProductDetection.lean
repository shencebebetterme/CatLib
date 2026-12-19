/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:11:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSharedRank

/-! # Boundary detection by comparing simultaneous fixed spaces -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {M : S → End ℂ W}
local notation "L" => intertwining B p q M

def sharedQuotient (l p q c : S) :=
  (sharedValues B l p q c).map (allValues B p q).mkQ

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)
include ok size hr irr pq qc first last

theorem shared_single [FiniteDimensional ℂ W] (lift : CanLift B p q M)
    (f : L) (ne : f ≠ 0) :
    finrank ℂ (invisible B) ≤ finrank ℂ ((sharedValues B l p q c).map
      ((testValues M (active p q)).mkQ.comp f.val)) := by
  let J := LinearMap.toSpanSingleton ℂ (↥L) f
  have inj : Function.Injective J := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a h
    exact (smul_eq_zero.mp (show a • f = 0 from h)).resolve_right ne
  refine le_trans (b := finrank ℂ (invisible B) * finrank ℂ ℂ) (by simp) ?_
  apply shared_rank ok size hr irr pq qc first last lift J inj
  intro a v hv
  refine ⟨a • v,Submodule.smul_mem _ a hv,?_⟩
  change (testValues M (active p q)).mkQ (f.val (a • v)) = _
  rw [map_smul]
  rfl

theorem shared_direct :
    finrank ℂ (invisible B) ≤ finrank ℂ (sharedQuotient B l p q c) := by
  let M (i : S) := B.ρ (D i)
  let f : intertwining B p q M := ⟨LinearMap.id,fun _ _ => rfl⟩
  have ne : f ≠ 0 := by
    intro e
    apply (bot_ne_top : (⊥ : Subrepresentation B.ρ) ≠ ⊤)
    apply top_unique
    intro v _
    exact (show v = 0 from LinearMap.congr_fun (congrArg Subtype.val e) v)
  let : (N).Normal := packet_normal ok pq hr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  exact shared_single ok size hr irr pq qc first last (canLift_of_semisimple (part B N) ss) f ne

/-- The excess fixed dimension of the product over the two factors
bounds all classes undetected on the boundary. -/
theorem product_bound :
    finrank ℂ (invisible B) + finrank ℂ (jointFixed B l p q c) ≤
      finrank ℂ (productFixed B l p q c) := by
  rw [← crossing_rank]
  apply Nat.add_le_add_right
  have h : sharedValues B l p q c ≤ crossingValues B l p q c :=
    le_trans inf_le_left inf_le_left
  exact (shared_direct ok size hr irr pq qc first last).trans
    ((Submodule.finrank_map_le _ _).trans (Submodule.finrank_mono h))

theorem detect_product
    (small : finrank ℂ (productFixed B l p q c) ≤ finrank ℂ (jointFixed B l p q c)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok size loc
  have w : WindowWitness B a v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  have := product_bound ok size hr irr pq qc first last
  omega

theorem detect_shared (U : Subrepresentation (part B N)) (atom : IsAtom U)
    (small : finrank ℂ (sharedSpan B l p q c (matrices B p q U)) <
      finrank ℂ (intertwining B p q (matrices B p q U))) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  intro a loc
  by_contra fail
  choose v hv using omitted B a ok size loc
  have w : WindowWitness B a v := ⟨hr,ok,size,irr,loc,fail,hv⟩
  let := Defect.finite B ok size hr irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  exact small.not_ge ((Nat.le_mul_of_pos_left _ pos).trans
    (shared_bound ok size hr irr pq qc first last (canLift_of_onto (onto_simple U atom))))

end CatLib.Frobenius.External.Chord.PacketTest
