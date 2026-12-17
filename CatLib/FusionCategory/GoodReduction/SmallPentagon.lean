/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:43:27 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.SquareZeroPentagon
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Solving the pentagon over a small extension

To remove one nonzero obstruction entry, project the small kernel along
that entry, solve the scalar cocycle equation, and subtract the resulting
correction in that direction. All entries already zero stay zero. Finite
induction on the equations suffices even for infinite-dimensional kernels.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.PentagonCoordinates
open CatLib.Affine
set_option maxHeartbeats 800000

variable {I M S T k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [CommRing S] [CommRing T] [Field k]

/-- The normalized fourth cocycles on the special fiber admit primitives
preserving the first two unit positions. -/
def Exact (N : Rules I M) (A : Triple I M k) : Prop :=
  ∀ {P : Quad I M k}, Supported N P → Closed A P →
    (∀ a b c d e x y t u i j r l m n, a = N.unit ∨ b = N.unit →
      P a b c d e x y t u i j r l m n = 0) →
    ∃ B : Triple I M k, Admissible N B ∧
      (∀ a b c d p q, a = N.unit ∨ b = N.unit → B a b c d p q = 0) ∧ differential A B = P

variable {π : S →+* T} {r : T →+* k} (hk : ResidueKernel π (r.comp π))

private theorem special_primitive {F : Triple I M S} (ha : Admissible N F) (hu : Normalized N F)
    (h : defect (mapTriple π F) = 0) (he : Exact N (mapTriple (r.comp π) F)) :
    letI := hk.moduleKer
    ∀ φ : RingHom.ker π →ₗ[k] k,
      ∃ B : Triple I M S, Admissible N (mapTriple (r.comp π) B) ∧
      (∀ a b c d p q, a = N.unit ∨ b = N.unit → (r.comp π) (B a b c d p q) = 0) ∧
      differential (mapTriple (r.comp π) F) (mapTriple (r.comp π) B) = mapQuad φ (obstruction h) := by
  let := hk.moduleKer
  intro φ
  have hs : Supported N (mapQuad φ (obstruction h)) := by
    intro a b c d e x y t u i j l p m n hn
    apply supported_obstruction ha h
    intro hh
    exact hn (by simp [mapQuad,hh])
  have hz : ∀ a b c d e x y t u i j l p m n, a = N.unit ∨ b = N.unit →
      mapQuad φ (obstruction h) a b c d e x y t u i j l p m n = 0 := by
    intro a b c d e x y t u i j l p m n hab
    have ho : obstruction h a b c d e x y t u i j l p m n = 0 := by
      apply Subtype.ext
      rcases hab with rfl|rfl
      · exact hu.defect_first ha _ _ _ _ _ _ _ _ _ _ _ _ _ _
      · exact hu.defect_middle ha _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp [mapQuad,ho]
  obtain ⟨C,hC,hC₀,hδ⟩ := he hs ((closed_obstruction hk h).map φ) hz
  let B : Triple I M S := fun a b c d p q => (hk.surj (C a b c d p q)).choose
  have hb : mapTriple (r.comp π) B = C := by
    funext a b c d p q
    exact (hk.surj _).choose_spec
  exact ⟨B,hb.symm ▸ hC,fun a b c d p q h₀ => by
      change mapTriple _ B a b c d p q = 0
      rw [hb,hC₀ _ _ _ _ _ _ h₀],by rw [hb,hδ]⟩

/-- A pentagon equation is indexed by nine labels and six multiplicity slots. -/
abbrev Site (I M : Type) := I × I × I × I × I × I × I × I × I × M × M × M × M × M × M

def value {R : Type} (P : Quad I M R) : Site I M → R
  | ⟨a,b,c,d,e,x,y,s,t,i,j,l,p,m,n⟩ => P a b c d e x y s t i j l p m n

include hk in
private theorem one_step {F : Triple I M S} (ha : Admissible N F) (hu : Normalized N F)
    (h : defect (mapTriple π F) = 0) (he : Exact N (mapTriple (r.comp π) F)) (i : Site I M) :
    ∃ G : Triple I M S, Admissible N G ∧ Normalized N G ∧ mapTriple π G = mapTriple π F ∧
      value (defect G) i = 0 ∧ ∀ j, value (defect F) j = 0 → value (defect G) j = 0 := by
  let := hk.moduleKer
  let u := value (obstruction h) i
  by_cases hz : u = 0
  · exact ⟨F,ha,hu,rfl,congrArg Subtype.val hz,fun _ hj => hj⟩
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k hz
  obtain ⟨B,hB,hB₀,hδ⟩ := special_primitive hk ha hu h he φ
  let G := F - u.val • B
  have same (a b c d p q) (h₀ : (r.comp π) (B a b c d p q) = 0) :
      G a b c d p q = F a b c d p q := by
    change F a b c d p q - u.val * B a b c d p q = _
    rw [mul_comm,hk.small _ _ h₀ u.property,sub_zero]
  have hG : Admissible N G := by
    intro a b c d p q hn
    by_cases h₀ : (r.comp π) (B a b c d p q) = 0
    · rw [same a b c d p q h₀] at hn
      exact ha _ _ _ _ _ _ hn
    · exact hB a b c d p q h₀
  have hG₀ : Normalized N G := by
    constructor
    · intro a b c j hj q
      rw [same _ _ _ _ _ _ (hB₀ _ _ _ _ _ _ (.inl rfl)),hu.first _ _ _ _ hj]
    · intro a b c j hj q
      rw [same _ _ _ _ _ _ (hB₀ _ _ _ _ _ _ (.inr rfl)),hu.middle _ _ _ _ hj]
  have effect (j : Site I M) :
      value (defect G) j = (value (obstruction h) j - φ (value (obstruction h) j) • u).val := by
    have eq := obstruction_sub_smul hk r rfl h u B
    dsimp only at eq
    rw [hδ] at eq
    exact congrArg (fun P => (value P j).val) eq
  refine ⟨G,hG,hG₀,reduction_sub_smul u F B,?_,?_⟩
  · rw [effect]
    change (u - φ u • u).val = 0
    rw [hφ,one_smul,sub_self]
    rfl
  · intro j hj
    have hv : value (obstruction h) j = 0 := Subtype.ext hj
    rw [effect,hv,map_zero,zero_smul,sub_zero]
    rfl

include hk in
/-- A normalized lift of the coefficients can be made associative without
changing its reduction. There is no finiteness hypothesis on the kernel. -/
theorem correct (F : Triple I M S) (ha : Admissible N F) (hu : Normalized N F)
    (h : defect (mapTriple π F) = 0) (he : Exact N (mapTriple (r.comp π) F)) :
    ∃ G : Triple I M S, Admissible N G ∧ Normalized N G ∧ mapTriple π G = mapTriple π F ∧
      defect G = 0 := by
  classical
  have fix (s : Finset (Site I M)) :
      ∃ G : Triple I M S, Admissible N G ∧ Normalized N G ∧ mapTriple π G = mapTriple π F ∧
        ∀ j ∈ s, value (defect G) j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨F,ha,hu,rfl,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨G,hG,hG₀,hπ,hg⟩ := ih
      have hρ : mapTriple (r.comp π) G = mapTriple (r.comp π) F :=
        congrArg (mapTriple r) hπ
      obtain ⟨H,hH,hH₀,hHπ,hi,hj⟩ :=
        one_step hk hG hG₀ (by rw [hπ,h]) (by rw [hρ];exact he) i
      refine ⟨H,hH,hH₀,hHπ.trans hπ,?_⟩
      intro j hmem
      rcases Finset.mem_insert.mp hmem with rfl|hs
      · exact hi
      · exact hj j (hg j hs)
  obtain ⟨G,hG,hG₀,hπ,hg⟩ := fix Finset.univ
  refine ⟨G,hG,hG₀,hπ,?_⟩
  funext a b c d e x y s t i j l p m n
  exact hg (a,b,c,d,e,x,y,s,t,i,j,l,p,m,n) (Finset.mem_univ _)

end CatLib.FusionMultiplicity.PentagonCoordinates
