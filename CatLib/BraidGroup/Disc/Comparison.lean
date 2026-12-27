/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:22:20 +08:00
-/
module

public import CatLib.BraidGroup.Disc.Chart
public import CatLib.BraidGroup.Configuration.Presentation
public import CatLib.BraidGroup.Mirror

/-!
# From plane braids to mapping classes of the disc

Compress plane strands into the disc and follow them by an ambient isotopy.
Stacking one motion after another gives the reverse order of composition of
their endpoint homeomorphisms. Reversing the Artin word corrects the order
while fixing each positive half turn.
-/

@[expose] public section

open Function Equiv MulOpposite CatLib.PlaneConfiguration CatLib.ArtinBraid
open Path.Homotopic.Quotient renaming mk → pathClass

namespace CatLib.DiscBraid

noncomputable section

variable {n : ℕ}

theorem inDisc_range (x : Fiber n) :
    Set.range (inDisc x.val).val = punctures (standardPunctures n) := by
  rw [inDisc_endpoint]
  exact range_stdConf _ _

def strandsClass (a : StrandClass n) : DiscBraidGroup (standardPunctures n) :=
  Quotient.lift
    (fun γ : Path (origin n).val a.endpoint.val =>
      motionClass (inDisc_range (origin n)) (inDisc_range a.endpoint) (γ.map continuous_inDisc))
    (fun _ _ h => motionClass_eq_of_homotopic _ _
      (Path.Homotopic.map h ⟨inDisc,continuous_inDisc⟩)) a.path

theorem strandsClass_stack (a b : Strands n) :
    strandsClass (a.stack b).mkClass = strandsClass b.mkClass * strandsClass a.mkClass := by
  let γ := (b.path.map (continuous_relabel (labels a.endpoint))).cast
    (relabel_labels a.endpoint).symm rfl
  change motionClass (inDisc_range (origin n)) (inDisc_range (a.stack b).endpoint) ((a.path.trans γ).map continuous_inDisc) = _
  rw [Path.map_trans]
  refine (motionClass_trans (inDisc_range (origin n)) (inDisc_range a.endpoint)
    (inDisc_range (a.stack b).endpoint) (a.path.map continuous_inDisc)
    (γ.map continuous_inDisc)).trans (congrArg (· * strandsClass a.mkClass) ?_)
  refine motionClass_eq_of_range_eq (inDisc_range a.endpoint)
    (inDisc_range (a.stack b).endpoint) (inDisc_range (origin n)) (inDisc_range b.endpoint)
    (γ := γ.map continuous_inDisc) (γ' := b.path.map continuous_inDisc) ?_
  intro t
  change Set.range (inDisc (relabel (labels a.endpoint) (b.path t))).val =
    Set.range (inDisc (b.path t)).val
  rw [inDisc_relabel]
  exact (labels a.endpoint).surjective.range_comp _

theorem strandsClass_mul (a b : StrandClass n) :
    strandsClass (a*b) = strandsClass b * strandsClass a := by
  obtain ⟨a,γ⟩ := a
  obtain ⟨b,δ⟩ := b
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
  obtain ⟨δ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective δ
  let x : Strands n := ⟨a,γ⟩
  let y : Strands n := ⟨b,δ⟩
  change strandsClass (x.mkClass * y.mkClass) = _
  rw [← Strands.mkClass_stack]
  exact strandsClass_stack x y

def expandStrands {p : Perm (Fin n)} (γ : Path (stdConf n 1) (stdConf n p)) : Strands n where
  endpoint := ⟨relabel p (origin n).val, (sort_relabel _ _).trans (origin n).property⟩
  path := (γ.map continuous_inPlane).cast (by rw [inPlane_std]; rfl) (inPlane_std _).symm

theorem strandsClass_expand {p : Perm (Fin n)} (γ : Path (stdConf n 1) (stdConf n p)) :
    strandsClass (expandStrands γ).mkClass =
      motionClass (range_stdConf n 1) (range_stdConf n p) γ := by
  have h₀ : stdConf n 1 = inDisc (origin n).val := inDisc_origin.symm
  have h₁ : stdConf n p = inDisc (expandStrands γ).endpoint.val := by
    change _ = inDisc (relabel p (origin n).val)
    apply Subtype.ext
    rw [inDisc_relabel,inDisc_origin]
    rfl
  let δ := ((expandStrands γ).path.map continuous_inDisc).cast h₀ h₁
  have e := interpolate_homotopy γ (δ := δ) (fun _ => rfl)
  rw [← motionClass_eq_of_homotopic _ _ e]
  exact motionClass_eq_of_range_eq (inDisc_range (origin n)) (inDisc_range (expandStrands γ).endpoint) (range_stdConf n 1) (range_stdConf n p) (γ := (expandStrands γ).path.map continuous_inDisc) (γ' := δ) (fun _ => rfl)

theorem stdConf_surjective {b : DiscConf n} (h : Set.range b.val =
    punctures (standardPunctures n)) : ∃ p : Perm (Fin n), b = stdConf n p := by
  have h₀ : ∀ i, ∃ j : Fin n, (standardCoord n j : ℂ) = b.val i :=
    fun i => mem_punctures_standardPunctures.mp (h ▸ Set.mem_range_self i)
  choose f hf using h₀
  have hi : Injective f := fun i j hij =>
    b.property.1 (by rw [← hf i, ← hf j, hij])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi),
    Subtype.ext (funext fun i => (hf i).symm)⟩

theorem strandsClass_surjective (n : ℕ) :
    Surjective (strandsClass (n := n)) := by
  intro g
  obtain ⟨h,rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨b,hb,γ,-,he⟩ := exists_path_motionClass_eq h (range_stdConf n 1)
  obtain ⟨p,rfl⟩ := stdConf_surjective hb
  exact ⟨_, (strandsClass_expand γ).trans he⟩

/-- The comparison homomorphism on a nonempty family of strands. -/
def toDisc (m : ℕ) : GroupOn (m+1) →* DiscBraidGroup (standardPunctures (m+1)) :=
  MonoidHom.mk'
    (fun β => strandsClass (strandMulEquiv _ (artinEquiv m (GroupOn.reverse _ β).unop)))
    (by intros; rw [map_mul, unop_mul, map_mul, map_mul, strandsClass_mul])

theorem toDisc_surjective (m : ℕ) : Surjective (toDisc m) := by
  intro g
  obtain ⟨x,rfl⟩ := strandsClass_surjective _ g
  obtain ⟨y,rfl⟩ := (strandMulEquiv _).surjective x
  obtain ⟨z,rfl⟩ := (artinEquiv m).surjective y
  refine ⟨(GroupOn.reverse _ z).unop, ?_⟩
  change strandsClass (strandMulEquiv _ (artinEquiv m
    (GroupOn.reverse _ (GroupOn.reverse _ z).unop).unop)) = _
  rw [GroupOn.unop_reverse_unop_reverse]

theorem toDisc_of_motion {m : ℕ} {β : GroupOn (m+1)} {p : Perm (Fin (m+1))}
    (γ : Path (stdConf (m+1) 1) (stdConf (m+1) p))
    (h : loop (expandStrands γ).forget = artinEquiv m (GroupOn.reverse _ β).unop) :
    toDisc m β = motionClass (range_stdConf _ 1) (range_stdConf _ p) γ := by
  change strandsClass (strandMulEquiv _ (artinEquiv m (GroupOn.reverse _ β).unop)) = _
  rw [← h]
  exact (congrArg strandsClass ((strandEquiv _).left_inv (expandStrands γ).mkClass)).trans
    (strandsClass_expand γ)

end
end CatLib.DiscBraid
