/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:14:22 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Evaluation
public import CatLib.TwoCategory.StateSum.Pointed.Boundary

/-! # Boundary reflection positivity with independent bulk fields

A family of fillings shares a boundary vertex set. In the double we
keep the boundary vertices fixed and give distinct names to the two
sets of interior vertices. The normalized state-sum kernel is a Gram
matrix of wavefunctions, with columns indexed only by seam colors.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory
open scoped Bicategory

namespace StateSum
open Pointed.Pentagon
open scoped Classical ComplexConjugate Matrix ComplexOrder

variable {V W G I J : Type*} [Group G]

/-- Reverse orientation without changing any of the ordinary edge labels. -/
def oppositeOrdinary (C : Chain V) (G : Type*) [Group G] :
    Ordinary (opposite C) G ≃ Ordinary C G where
  toFun f := ⟨⟨f.val.val,(legal_opposite C _).mp f.val.property⟩,f.property⟩
  invFun f := ⟨⟨f.val.val,(legal_opposite C _).mpr f.val.property⟩,f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype V] [Fintype W] [Fintype G] [Fintype I]

/-- For phase-valued coefficients, orientation reversal conjugates the open
wavefunction at every prescribed boundary coloring. -/
theorem wave_opposite (N : Model G Circle) (C : Chain V) (p : I → V × V) (a : I → G) :
    wave (Unitary.complex N) (opposite C) p a = conj (wave (Unitary.complex N) C p a) := by
  unfold wave
  rw [map_sum]
  apply Fintype.sum_equiv (oppositeOrdinary C G)
  intro f
  change (if observe p f.val.val = a then _ else _) =
    conj (if observe p f.val.val = a then (amplitude (Unitary.complex N) C f.val.val).val else 0)
  split
  · rw [amplitude_complex,amplitude_opposite,amplitude_complex]
    exact Circle.coe_inv_eq_conj _
  · exact (map_zero _).symm

/-- Keep the boundary observations while extending the pool of vertex names. -/
theorem wave_rename (M : Model G ℂˣ) (i : V ↪ W) (C : Chain V) (p : I → V × V) (a : I → G) :
    wave M (C.map (rename i)) (fun k => (i (p k).1,i (p k).2)) a = wave M C p a := by
  symm
  apply Fintype.sum_equiv (renameFields i C)
  intro g
  have h : observe (fun k => (i (p k).1,i (p k).2)) ((renameFields i C g).val.val) =
      observe p g.val.val := funext fun _ => spread_apply _ _ _ _
  rw [h]
  split
  · apply congrArg Units.val
    unfold amplitude
    rw [List.map_map]
    apply congrArg List.prod
    apply List.map_congr_left
    intro c _
    change weight M g.val.val c = weight M (spread i g.val.val) (rename i c)
    simp only [weight,rename,Function.comp_apply,spread_apply]
  · rfl

/-- A boundary-only kernel. The two bulk fields are summed independently
inside `wave`, before the common boundary coloring is contracted. -/
def interfaceKernel (M : Model G ℂˣ) (C : J → Chain V) (p : I → V × V) : Matrix J J ℂ :=
  Matrix.of fun i j =>
    interface M M (C i) (opposite (C j)) p p (fun a b => if a = b then 1 else 0)

/-- The rows of the boundary state matrix. -/
def waveMatrix (N : Model G Circle) (C : J → Chain V) (p : I → V × V) :
    Matrix J (I → G) ℂ := Matrix.of fun i a => wave (Unitary.complex N) (C i) p a

theorem interface_gram (N : Model G Circle) (C : J → Chain V) (p : I → V × V) :
    interfaceKernel (Unitary.complex N) C p = waveMatrix N C p * (waveMatrix N C p)ᴴ := by
  ext i j
  simp [interfaceKernel,interface,waveMatrix,Matrix.mul_apply,mul_ite,ite_mul,wave_opposite]

theorem interface_positive [Finite J] (N : Model G Circle) (C : J → Chain V) (p : I → V × V) :
    (interfaceKernel (Unitary.complex N) C p).PosSemidef := by
  rw [interface_gram]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- A parametrization of all common edges may replace the canonical seam,
including repeated observations of the same edge. -/
theorem transparent_of_edges (M : Model G ℂˣ) (C D : Chain V) (p : I → V × V)
    (e : ∀ x y, Edge C x y ∧ Edge D x y ↔ ∃ i, p i = (x,y)) :
    Z M (C ++ D) = ((Fintype.card G : ℂ) ^ Fintype.card (Active (C ++ D)))⁻¹ *
      interface M M C D p p (fun a b => if a = b then 1 else 0) := by
  rw [← transparent M C D,interface_expansion,interface_expansion]
  have he (f : Ordinary C G) (g : Ordinary D G) :
      observe p f.val.val = observe p g.val.val ↔ Agree f g := by
    constructor
    · intro h x y a b
      obtain ⟨i,d⟩ := (e x y).mp ⟨a,b⟩
      simpa only [observe,d] using congrFun h i
    · intro h
      funext i
      have d := (e (p i).1 (p i).2).mpr ⟨i,rfl⟩
      exact h _ _ d.1 d.2
  simp only [matching,he]

namespace Boundary
variable {S U : Type*}

/-- A vertex is either on the seam, or in the interior tagged by its side. -/
abbrev Double (S U : Type*) := S ⊕ (Bool × U)

/-- Keep boundary names and split interior names into two disjoint copies. -/
def copy (b : Bool) : S ⊕ U ↪ Double S U where
  toFun := Sum.map id (fun u => (b,u))
  inj' := by
    intro x y h
    cases x <;> cases y <;> simp_all

/-- The geometric chain obtained by sewing two independent interiors along
the common boundary, reflecting the orientation of the right copy. -/
def sewn (C D : Chain (S ⊕ U)) : Chain (Double S U) :=
  C.map (rename (copy false)) ++ opposite (D.map (rename (copy true)))

/-- A list of oriented boundary observations recovers the entire common
edge set. Vertices of the seam not used by the chains may be omitted. -/
def Fits (p : I → S × S) (C : Chain (S ⊕ U)) : Prop :=
  ∀ x y, Edge C (.inl x) (.inl y) ↔ ∃ i, p i = (x,y)

/-- Read a boundary observation in an arbitrary enlarged vertex type. -/
def ports (p : I → S × S) (U : Type*) (i : I) : (S ⊕ U) × (S ⊕ U) :=
  (.inl (p i).1,.inl (p i).2)

variable {p : I → S × S} {C D : Chain (S ⊕ U)}

omit [Fintype I] in
theorem on_copy (b : Bool) (x y : S) :
    Edge (C.map (rename (copy b))) (.inl x) (.inl y) ↔ Edge C (.inl x) (.inl y) :=
  edge_rename (copy b) C (.inl x) (.inl y)

theorem edge_range {x y : Double S U} {b : Bool}
    (h : Edge (C.map (rename (copy b))) x y) : x ∈ Set.range (copy b) := by
  obtain ⟨c,hc,i,_,rfl,_⟩ := h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
  exact ⟨t.v i,rfl⟩

theorem side {x : U} {b s : Bool} {y : Double S U}
    (h : Edge (C.map (rename (copy b))) (.inr (s,x)) y) : b = s := by
  obtain ⟨a,e⟩ := edge_range h
  cases a <;> simp [copy] at e
  exact e.1

theorem shared_vertex {x y : Double S U} (a : Edge (C.map (rename (copy false))) x y)
    (b : Edge (D.map (rename (copy true))) x y) : ∃ s : S, x = .inl s := by
  rcases x with s | ⟨s,x⟩
  · exact ⟨s,rfl⟩
  · exact Bool.false_ne_true ((side a).trans (side b).symm) |>.elim

omit [Fintype I] in
theorem shared (h : Fits p C) (k : Fits p D) (x y : Double S U) :
    Edge (C.map (rename (copy false))) x y ∧
      Edge (opposite (D.map (rename (copy true)))) x y ↔
      ∃ i, ports p (Bool × U) i = (x,y) := by
  rw [edge_opposite]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := shared_vertex a b
    obtain ⟨y,rfl⟩ := shared_vertex a.symm b.symm
    obtain ⟨i,e⟩ := (h x y).mp ((on_copy false _ _).mp a)
    exact ⟨i,by simp [ports,e]⟩
  · rintro ⟨i,e⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨(on_copy false _ _).mpr ((h _ _).mpr ⟨i,rfl⟩),
      (on_copy true _ _).mpr ((k _ _).mpr ⟨i,rfl⟩)⟩

/-- Vertices of the seam and of each interior entering the normalization. -/
abbrev Rim (p : I → S × S) := {s : S // ∃ i, p i = (s,s)}
abbrev Interior (C : Chain (S ⊕ U)) := {x : U // Edge C (.inr x) (.inr x)}

omit [Fintype I] in
theorem rim (h : Fits p C) (k : Fits p D) (s : S) :
    Edge (sewn C D) (.inl s) (.inl s) ↔ ∃ i, p i = (s,s) := by
  rw [sewn,edge_append,edge_opposite,on_copy,on_copy,h,k,or_self]

theorem interiorL (x : U) :
    Edge (sewn C D) (.inr (false,x)) (.inr (false,x)) ↔ Edge C (.inr x) (.inr x) := by
  rw [sewn,edge_append,edge_opposite,or_iff_left (fun e => Bool.false_ne_true (side e).symm)]
  exact edge_rename (copy false) _ (.inr x) (.inr x)

theorem interiorR (x : U) :
    Edge (sewn C D) (.inr (true,x)) (.inr (true,x)) ↔ Edge D (.inr x) (.inr x) := by
  rw [sewn,edge_append,edge_opposite,or_iff_right (fun e => Bool.false_ne_true (side e))]
  exact edge_rename (copy true) _ (.inr x) (.inr x)

/-- The two interiors contribute separately, and each seam vertex appears once. -/
def activeEquiv (h : Fits p C) (k : Fits p D) :
    Active (sewn C D) ≃ Rim p ⊕ (Interior C ⊕ Interior D) where
  toFun
    | ⟨.inl s,e⟩ => .inl ⟨s,(rim h k s).mp e⟩
    | ⟨.inr (false,x),e⟩ => .inr (.inl ⟨x,(interiorL x).mp e⟩)
    | ⟨.inr (true,x),e⟩ => .inr (.inr ⟨x,(interiorR x).mp e⟩)
  invFun
    | .inl ⟨s,e⟩ => ⟨.inl s,(rim h k s).mpr e⟩
    | .inr (.inl ⟨x,e⟩) => ⟨.inr (false,x),(interiorL x).mpr e⟩
    | .inr (.inr ⟨x,e⟩) => ⟨.inr (true,x),(interiorR x).mpr e⟩
  left_inv := by rintro ⟨s | ⟨b,x⟩,e⟩; · rfl
                 cases b <;> rfl
  right_inv := by rintro (s | x | y) <;> rfl

/-- Inclusion of the signed boundary tetrahedra into the filling. -/
def incl (U : Type*) (t : Tet S) : Tet (S ⊕ U) := Sum.inl ∘ t

/-- Up to cancelling internal tetrahedra, the signed boundary is `P - Q`.
Both lists retain multiplicities and the ordering of every tetrahedron. -/
def Fills (P Q : List (Tet S)) (C : Chain (S ⊕ U)) : Prop :=
  ∃ T, (boundary C true).Perm (P.map (incl U) ++ T) ∧
    (boundary C false).Perm (Q.map (incl U) ++ T)

def liftTet (i : V ↪ W) (t : Tet V) : Tet W := i ∘ t

omit [Fintype V] [Fintype W] in
theorem boundary_rename (i : V ↪ W) (C : Chain V) (b : Bool) :
    boundary (C.map (rename i)) b = (boundary C b).map (liftTet i) := by
  unfold boundary
  induction C with
  | nil => rfl
  | cons c C ih =>
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih,List.map_append]
    have h : faces (rename i c) b = (faces c b).map (liftTet i) := by
      cases c with
      | mk v s => cases s <;> cases b <;> rfl
    rw [h]

variable {P Q : List (Tet S)}

theorem Fills.copy_side (a : Fills P Q C) (b : Bool) :
    Fills P Q (C.map (rename (copy b))) := by
  obtain ⟨T,u,v⟩ := a
  refine ⟨T.map (liftTet (copy b)), ?_, ?_⟩
  · rw [boundary_rename]
    have t := u.map (liftTet (copy b))
    rw [List.map_append,List.map_map] at t
    exact t
  · rw [boundary_rename]
    have t := v.map (liftTet (copy b))
    rw [List.map_append,List.map_map] at t
    exact t

/-- Matching signed tetrahedra suffice for cancellation on the double. -/
theorem Fills.closed (a : Fills P Q C) (b : Fills P Q D) : Closed (sewn C D) := by
  obtain ⟨T,u,v⟩ := a.copy_side false
  obtain ⟨T',u',v'⟩ := b.copy_side true
  have app (X Y : Chain (Double S U)) (s : Bool) :
      boundary (X ++ Y) s = boundary X s ++ boundary Y s := List.flatMap_append
  rw [Closed,sewn,app,app,boundary_opposite,boundary_opposite]
  refine (u.append v').trans (List.Perm.trans ?_ (v.append u').symm)
  rw [← Multiset.coe_eq_coe]
  simp only [← Multiset.coe_add]
  ac_rfl

variable [Fintype S] [Fintype U]

/-- Exact transparent sewing formula with the normalization separated
into the seam contribution and the contributions of the two halves. -/
theorem sewn_phase (N : Model G Circle) (h : Fits p C) (k : Fits p D) :
    Z (Unitary.complex N) (sewn C D) =
      ((Fintype.card G : ℂ) ^ (Fintype.card (Rim p) +
        (Fintype.card (Interior C) + Fintype.card (Interior D))))⁻¹ *
      ∑ a, wave (Unitary.complex N) C (ports p U) a *
        conj (wave (Unitary.complex N) D (ports p U) a) := by
  have card := Fintype.card_congr (activeEquiv h k)
  rw [Fintype.card_sum,Fintype.card_sum] at card
  have t := transparent_of_edges (Unitary.complex N) _ _ _ (shared h k)
  change Z _ (sewn C D) = ((Fintype.card G : ℂ) ^ Fintype.card (Active (sewn C D)))⁻¹ * _ at t
  rw [t,card]
  have L (a : I → G) : wave (Unitary.complex N) (C.map (rename (copy false)))
      (ports p (Bool × U)) a = wave (Unitary.complex N) C (ports p U) a :=
    wave_rename _ (copy false) C (ports p U) a
  have R (a : I → G) : wave (Unitary.complex N) (D.map (rename (copy true)))
      (ports p (Bool × U)) a = wave (Unitary.complex N) D (ports p U) a :=
    wave_rename _ (copy true) D (ports p U) a
  simp [interface,wave_opposite,L,R,mul_ite,ite_mul]

/-- State sums on the actual double, with independent interiors. -/
def matrix (M : Model G ℂˣ) (F : J → Chain (S ⊕ U)) : Matrix J J ℂ :=
  Matrix.of fun i j => Z M (sewn (F i) (F j))

/-- Normalize the boundary state by the gauge volume of its own interior. -/
def vectors (N : Model G Circle) (F : J → Chain (S ⊕ U)) (p : I → S × S) : Matrix J (I → G) ℂ :=
  Matrix.of fun i a => ((Fintype.card G : ℂ) ^ Fintype.card (Interior (F i)))⁻¹ *
    wave (Unitary.complex N) (F i) (ports p U) a

/-- For phase coefficients the Gram formula applies even to open doubles. -/
theorem gram_phase (N : Model G Circle) (F : J → Chain (S ⊕ U)) (p : I → S × S)
    (h : ∀ i, Fits p (F i)) :
    matrix (Unitary.complex N) F = ((Fintype.card G : ℝ) ^ Fintype.card (Rim p))⁻¹ •
      (vectors N F p * (vectors N F p)ᴴ) := by
  ext i j
  rw [Matrix.smul_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_pow,
    Complex.ofReal_natCast,Matrix.mul_apply]
  unfold matrix
  rw [Matrix.of_apply,sewn_phase _ (h i) (h j),Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [vectors,Matrix.conjTranspose_apply,Matrix.of_apply,Complex.star_def,
    map_mul,map_inv₀,map_pow,map_natCast,pow_add,mul_inv]
  ac_rfl

/-- All filling kernels use the same gauge and the same boundary state space. -/
theorem gram (M : Model G ℂˣ) (F : J → Chain (S ⊕ U)) (p : I → S × S)
    (h : ∀ i, Fits p (F i)) (closed : ∀ i j, Closed (sewn (F i) (F j))) :
    matrix M F = ((Fintype.card G : ℝ) ^ Fintype.card (Rim p))⁻¹ •
      (vectors (Unitary.polar M) F p * (vectors (Unitary.polar M) F p)ᴴ) := by
  obtain ⟨E⟩ := Unitary.polar_gauge M
  rw [← gram_phase _ _ p h]
  exact Matrix.ext fun i j => Z_gauge E (closed i j)

/-- For a unitary twist, positivity only requires common edge observations. -/
theorem positive_phase [Finite J] (N : Model G Circle) (F : J → Chain (S ⊕ U))
    (p : I → S × S) (h : ∀ i, Fits p (F i)) :
    (matrix (Unitary.complex N) F).PosSemidef := by
  rw [gram_phase N F p h]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)

/-- Positivity for the genuine boundary gluing of a finite family of fillings. -/
theorem positive [Finite J] (M : Model G ℂˣ) (F : J → Chain (S ⊕ U)) (p : I → S × S)
    (h : ∀ i, Fits p (F i)) (closed : ∀ i j, Closed (sewn (F i) (F j))) :
    (matrix M F).PosSemidef := by
  rw [gram M F p h closed]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by positivity)

/-- Reflection positivity for genuine fillings of the same signed boundary.
The hypotheses are checked on one filling at a time. -/
theorem positive_of_fills [Finite J] (M : Model G ℂˣ) (F : J → Chain (S ⊕ U))
    (p : I → S × S) (h : ∀ i, Fits p (F i)) (b : ∀ i, Fills P Q (F i)) :
    (matrix M F).PosSemidef :=
  positive M F p h (fun i j => (b i).closed (b j))

/-- The sewn kernel and its boundary vectors have exactly the same rank. -/
theorem rank_eq [Fintype J] (M : Model G ℂˣ) (F : J → Chain (S ⊕ U))
    (p : I → S × S) (h : ∀ i, Fits p (F i)) (b : ∀ i, Fills P Q (F i)) :
    (matrix M F).rank = (vectors (Unitary.polar M) F p).rank := by
  rw [gram M F p h (fun i j => (b i).closed (b j)),← smul_one_smul ℂ,
    Complex.real_smul,mul_one,Matrix.rank_smul_of_mem_nonZeroDivisors,
    Matrix.rank_self_mul_conjTranspose]
  exact mem_nonZeroDivisors_of_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))

/-- The number of independent states is bounded by the dimension of the
boundary state space, uniformly in the number and sizes of the fillings. -/
theorem rank_le [Fintype J] (M : Model G ℂˣ) (F : J → Chain (S ⊕ U))
    (p : I → S × S) (h : ∀ i, Fits p (F i)) (b : ∀ i, Fills P Q (F i)) :
    (matrix M F).rank ≤ Fintype.card G ^ Fintype.card I := by
  rw [rank_eq M F p h b,← Fintype.card_fun]
  exact Matrix.rank_le_card_width _

end Boundary

end StateSum
end CatLib.TwoCategory
