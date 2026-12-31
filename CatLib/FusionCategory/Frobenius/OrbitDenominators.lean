/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:36:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedCharacters

/-! # Common denominators for two orbits of places -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G]
  {L : Type} [Field L] {S : Set N}

def available (ρ : G →* RingAut N) (W : ValuationSubring N) (S : Set N) : Prop :=
  S ⊆ invariants ρ ∧ (∀ a ∈ S, W.valuation a = 1) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ≠ b → W.valuation (a-b) = 1

def localOrbit (ρ : G →* RingAut N) : Prop :=
  ∀ z, IsLocallyConstant fun g => ρ g z

def common (ρ : G →* RingAut N) (U W : ValuationSubring N) :=
  bounded ρ U ⊓ bounded ρ W

omit [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
theorem common_stable : Stable ρ (common ρ U W) :=
  fun g x h => ⟨bounded_stable g x h.1,bounded_stable g x h.2⟩

omit [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
theorem available.bad (h : available ρ W S) (d : localOrbit ρ) (x : N) :
    {c ∈ S | ∃ g, W.valuation (ρ g x + c) < 1}.Finite := by
  let bad (z : N) := {c ∈ S | W.valuation (z+c) < 1}
  have fin (z) : (bad z).Finite := Set.Subsingleton.finite (by
    rintro a ⟨ha,ma⟩ c ⟨hc,mc⟩
    by_contra ne
    have e := W.valuation.map_add (z+a) (-(z+c))
    rw [← sub_eq_add_neg,add_sub_add_left_eq_sub,h.2.2 _ ha _ hc ne,Valuation.map_neg] at e
    exact (max_lt ma mc).not_ge e)
  have t : (range fun g => ρ g x).Finite := (d x).range_finite
  apply (t.biUnion (fun i _ => fin i)).subset
  rintro c ⟨m,g,b⟩
  exact mem_iUnion₂.mpr ⟨_,mem_range_self g,m,b⟩

omit [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
theorem available.fraction (h : available ρ U S) (w : available ρ W S)
    (i : S.Infinite) (d : localOrbit ρ) (a : x ∈ U) :
    ∃ b ∈ common ρ U W, U.valuation b = 1 ∧ x*b ∈ common ρ U W := by
  obtain ⟨c,hc,v⟩ := i.exists_notMem_finite ((h.bad d x).union (w.bad d x))
  have fix : c ∈ invariants ρ := h.1 hc
  have above (g : G) : 1 ≤ U.valuation (ρ g x + c) := le_of_not_gt
    (fun m => v (.inl ⟨hc,g,m⟩))
  have bnd {R : ValuationSubring N} (hh : available ρ R S)
      (l : ∀ g, 1 ≤ R.valuation (ρ g x + c)) :
      (x+c)⁻¹ ∈ bounded ρ R ∧ x * (x+c)⁻¹ ∈ bounded ρ R := by
    constructor
    · apply bounded_iff.mpr
      intro g
      rw [map_inv₀,map_add,fix g,← R.valuation_le_one_iff,map_inv₀]
      exact inv_le_one_of_one_le₀ (l g)
    apply bounded_iff.mpr
    intro g
    rw [← div_eq_mul_inv,map_div₀,map_add,fix g]
    exact (R.valuation_le_one_iff _).mp (shifted (l g) (hh.2.1 _ hc))
  obtain ⟨b,f⟩ := bnd h above
  obtain ⟨b',f'⟩ := bnd w (fun g => le_of_not_gt (fun m => v (.inr ⟨hc,g,m⟩)))
  have e : U.valuation (x+c) = 1 := le_antisymm
    ((U.valuation.map_add _ _).trans (max_le ((U.valuation_le_one_iff _).mpr a) (h.2.1 _ hc).le))
    (by simpa using above 1)
  exact ⟨_,⟨b,b'⟩,by rw [map_inv₀,e,inv_one],f,f'⟩


def placed (f : U →+* L) : Prop := ∀ a : U, f a ≠ 0 ↔ U.valuation a.val = 1

theorem residue_placed (e : ResidueField U →+* L) : placed (e.comp (residue U)) := by
  intro a
  rw [RingHom.comp_apply,map_ne_zero_iff _ e.injective,residue_ne_zero_iff_isUnit,
    U.valuation_eq_one_iff]

omit [TotallyDisconnectedSpace G] [IsTopologicalGroup G] in
theorem fraction_lift (h : available ρ U S) (w : available ρ W S)
    (i : S.Infinite) (d : localOrbit ρ) {f : U →+* L} {t : W →+* L}
    (mf : placed f) (mt : placed t) (g : G)
    (e : ∀ a : U, a.val ∈ common ρ U W → ∃ b : W, ρ g a.val = b.val ∧ t b = f a)
    (x : U) : ∃ y : W, ρ g x.val = y.val ∧ t y = f x := by
  obtain ⟨b,v,r,p⟩ := h.fraction w i d x.2
  let B : U := ⟨_,bounded_le v.1⟩
  obtain ⟨b',eb,q⟩ := e B v
  obtain ⟨a',ea,u⟩ := e (x * B) p
  have ne : t b' ≠ 0 := q.symm ▸ (mf B).mpr r
  obtain ⟨z,mz⟩ := ((W.valuation_eq_one_iff b').mpr ((mt b').mp ne)).exists_right_inv
  have mem : ρ g x.val * b'.val = a'.val := by rw [← eb,← map_mul]; exact ea
  have eq : ρ g x.val = (a'*z).val := by
    change _ = a'.val * z.val
    rw [← mem,mul_assoc,show b'.val * z.val = 1 from congrArg Subtype.val mz,mul_one]
  refine ⟨a'*z,eq,mul_right_cancel₀ ne ?_⟩
  rw [← map_mul,show a' * z * b' = a' by rw [mul_assoc,mul_comm z,mz,mul_one],
    q,u,map_mul]

/-- Two places agreeing on invariants are conjugate, including their
residue maps. Only the restrictions to bounded elements are compared
before applying the profinite conjugacy theorem. -/
theorem conjugate_places (h : available ρ U S) (w : available ρ W S)
    (i : S.Infinite) (d : localOrbit ρ) {f : U →+* L} {t : W →+* L}
    (mf : placed f) (mt : placed t)
    (agree : ∀ a : U, ∀ b : W, a.val = b.val → a.val ∈ invariants ρ → f a = t b) :
    ∃ g, (∀ z, ρ g z ∈ W ↔ z ∈ U) ∧ ∀ a : U, ∀ b : W, ρ g a.val = b.val → t b = f a := by
  let Z := common ρ U W
  let st : Stable ρ Z := common_stable
  let _ := MulSemiringAction.compHom Z st.action
  let A : Z →+* U := Subring.inclusion (inf_le_left.trans bounded_le)
  let B : Z →+* W := Subring.inclusion (inf_le_right.trans bounded_le)
  have c (z : Z) : IsLocallyConstant fun g : G => g • z := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (d z.val) g] with a e
    exact Subtype.ext e
  obtain ⟨g,e⟩ := Affine.conjugate_lifts c (f.comp A) (t.comp B)
    (fun z m => agree _ _ rfl (fun a => congrArg Subtype.val (m a)))
  have left := fraction_lift h w i d mf mt g (fun a m =>
    ⟨B (g • (⟨_,m⟩ : Z)),rfl,e ⟨_,m⟩⟩)
  have right := fraction_lift w h i d mt mf g⁻¹ (by
    intro b v
    let z : Z := ⟨_,v.2,v.1⟩
    have u := e (g⁻¹ • z)
    rw [smul_inv_smul] at u
    exact ⟨A (g⁻¹ • z),rfl,u.symm⟩)
  refine ⟨g,fun x => ⟨fun a => ?_,fun a => ?_⟩,fun a b m => ?_⟩
  · obtain ⟨z,q,_⟩ := right ⟨_,a⟩
    change ρ g⁻¹ (ρ g x) = z.val at q
    rw [← RingAut.mul_apply,← map_mul,inv_mul_cancel,map_one,RingAut.one_apply] at q
    rw [q]
    exact z.2
  · obtain ⟨z,q,_⟩ := left ⟨_,a⟩
    exact (show ρ g x = z.val from q).symm ▸ z.2
  obtain ⟨b',q,r⟩ := left a
  exact (show b' = b from Subtype.ext (q.symm.trans m)) ▸ r

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
