/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.Walk
public import CatLib.FusionCategory.Connection.RightAction
public import CatLib.FusionCategory.Connection.Split

/-! # Principal horizontal translations from a single corner

The even translations come from a right action of the principal even
category. For the two odd intermediate steps we use the elementary
adjunction. Its double translation belongs to the even action, so the
maps on odd root fibres lift by taking mates. The idempotents obtained
this way split in the category of endofunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Horizontal
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Connection
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

variable {A C : Type*} [Category* A] [MonoidalCategory A] [Preadditive A] [Linear ℂ A]
    [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Vertex → C} {G : C ⥤ C} {g : Vertical V G edge} {u : Fin 7 → A}
    {L : A ⥤ C ⥤ C} [L.LaxMonoidal]

/-- The horizontal data of the principal corner. At the elementary
adjunction the compatibility of the counit suffices. No chosen
decomposition of a higher crossing is required. -/
structure Corner (g : Vertical V G edge) (u : Fin 7 → A) (L : A ⥤ C ⥤ C) [L.LaxMonoidal] where
  basis : Connection.Basis ℂ V
  generate : ∀ M : C, ∃ (n : ℕ) (t : Fin n → Vertex) (p : ∀ i, M ⟶ V (t i))
    (q : ∀ i, V (t i) ⟶ M), ∑ i, p i ≫ q i = 𝟙 M
  action : Connection.RightAction ℂ L G (V 0)
  add : ∀ M, (L.obj M).Additive
  lin : ∀ M, (L.obj M).Linear ℂ
  /-- Only self-dual principal labels occur on the selected paths.
  This avoids identifying the horizontal order of vertices 5 and 6 with
  their order on the vertical graph. -/
  label : ∀ i, i = 1 ∨ i = 2 ∨ i = 4 →
    ((L.obj (u i)).obj (V 0) ≅ V (Fin.castLE (by decide : 7 ≤ 28) i))
  F : C ⥤ C
  B : C ⥤ C
  fAdd : F.Additive
  bAdd : B.Additive
  fLin : F.Linear ℂ
  bLin : B.Linear ℂ
  φ : G ⋙ F ≅ F ⋙ G
  β : G ⋙ B ≅ B ⋙ G
  hA : Connection.Horizontal V F Forward.d
  hB : Connection.Horizontal V B Backward.d
  cA : Crossing ℂ hA g φ
  cB : Crossing ℂ hB g β
  cellsA : Displays cA Forward.D Forward.E
  cellsB : Displays cB Backward.D Backward.E
  adj : F ⊣ B
  cap : ∀ M, adj.counit.app (G.obj M) =
    (joinIso β φ).hom.app M ≫ G.map (adj.counit.app M)
  T : A
  pair : F ⋙ B ≅ L.obj T
  compatible : Factors.Compatible pair.hom (joinIso φ β) (action.χ T)

namespace Corner

variable (J : Corner g u L)

/-- The root returns after the two elementary horizontal moves. -/
theorem unit_retract :
    ∃ (i : L.obj (𝟙_ A) ⟶ L.obj J.T) (p : L.obj J.T ⟶ L.obj (𝟙_ A)), i ≫ p = 𝟙 _ := by
  let a : Fin (Forward.d 0 14) := ⟨0,by decide⟩
  let b : Fin (Backward.d 14 0) := ⟨0,by decide⟩
  let e : (L.obj (𝟙_ A)).obj (V 0) ≅ V 0 := (J.action.regular (𝟙_ A)).root.symm
  let i := J.hB.into 14 0 b ≫ J.B.map (J.hA.into 0 14 a)
  let p := J.B.map (J.hA.out 0 14 a) ≫ J.hB.out 14 0 b
  have h : i ≫ p = 𝟙 _ := by
    simp only [i,p,Category.assoc,← Category.assoc (J.B.map _),← J.B.map_comp,
      J.hA.dual,ite_true,J.B.map_id,Category.id_comp,J.hB.dual]
  obtain ⟨v,w,_,_,_,_,vw⟩ := SplitsAt.of_evaluation L J.action.χ J.action.maps
    J.action.ff J.T (𝟙_ A) (e.hom ≫ i ≫ J.pair.hom.app (V 0))
      (J.pair.inv.app (V 0) ≫ p ≫ e.inv) (by
        rw [Category.assoc,Category.assoc,Iso.hom_inv_id_app_assoc,← Category.assoc i,h,
          Category.id_comp,Iso.hom_inv_id])
  exact ⟨v,w,vw⟩

include J in
/-- Every even translation vanishes on the other component. It is
enough to check this for the elementary forward arrow. -/
theorem outside (M : A) (x : Vertex) (no : ¬ (x < 7 ∨ 21 ≤ x)) :
    𝟙 ((L.obj M).obj (V x)) = 0 := by
  let := J.bAdd
  let := J.add M
  let := J.action.invertible
  have e : 𝟙 (J.F.obj (V x)) = 0 := by
    rw [← J.hA.resolve]
    refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun a _ => ?_
    have q := (show ∀ i j, 0 < Forward.d i j → i < 7 ∨ 21 ≤ i by decide +kernel) x y a.pos
    exact (no q).elim
  have b : 𝟙 ((L.obj J.T).obj (V x)) = 0 := by
    have zero : 𝟙 ((J.F ⋙ J.B).obj (V x)) = 0 := by
      change 𝟙 (J.B.obj (J.F.obj (V x))) = 0
      rw [← J.B.map_id,e,J.B.map_zero]
    rw [← J.pair.inv_hom_id_app (V x),← Category.comp_id (J.pair.inv.app _),zero,
      comp_zero,zero_comp]
  have unit : 𝟙 ((L.obj (𝟙_ A)).obj (V x)) = 0 := by
    obtain ⟨i,p,h⟩ := J.unit_retract
    have r : i.app (V x) ≫ p.app (V x) = 𝟙 _ := congr_app h _
    rw [← r,← Category.comp_id (i.app _),b,comp_zero,zero_comp]
  let k : L.obj (𝟙_ A) ⋙ L.obj M ≅ L.obj M :=
    asIso (μ L (𝟙_ A) M) ≪≫ L.mapIso (λ_ M)
  have z : 𝟙 ((L.obj (𝟙_ A) ⋙ L.obj M).obj (V x)) = 0 := by
    change 𝟙 ((L.obj M).obj ((L.obj (𝟙_ A)).obj (V x))) = 0
    rw [← (L.obj M).map_id,unit,(L.obj M).map_zero]
  rw [← k.inv_hom_id_app (V x),← Category.comp_id (k.inv.app _),z,comp_zero,zero_comp]

include J in
theorem detect {X : C ⥤ C} [X.Additive] (χ : G ⋙ X ≅ X ⋙ G)
    (outside : ∀ x, ¬ (x < 7 ∨ 21 ≤ x) → 𝟙 (X.obj (V x)) = 0) : Detects (V 0) χ := by
  intro a b ha hb root
  have at_vertex (x : Vertex) : a.app (V x) = b.app (V x) := by
    by_cases live : x < 7 ∨ 21 ≤ x
    · apply building (P := fun i => a.app (V i) = b.app (V i)) root _ live
      intro y z yz eq
      have e : a.app (G.obj (V y)) = b.app (G.obj (V y)) := by
        apply (cancel_mono (χ.hom.app (V y))).mp
        rw [ha,hb,eq]
      have h := congrArg (fun u => X.map (g.into y z) ≫ u ≫ X.map (g.out y z)) e
      simpa only [NatTrans.naturality_assoc,← X.map_comp,
        g.dual y z yz,X.map_id,Category.comp_id] using h
    rw [← Category.id_comp (a.app _),← Category.id_comp (b.app _),outside x live,
      zero_comp,zero_comp]
  ext M
  obtain ⟨n,t,p,q,h⟩ := J.generate M
  rw [← Category.id_comp (a.app _),← Category.id_comp (b.app _),← X.map_id,← h]
  simp only [X.map_sum,Preadditive.sum_comp,X.map_comp,Category.assoc,
    NatTrans.naturality,at_vertex]

theorem even_detect (M : A) : Detects (V 0) (J.action.χ M) := by
  let := J.add M
  exact J.detect _ (J.outside M)

theorem odd_detect (M : A) : Detects (V 0) (joinIso (J.action.χ M) J.φ) := by
  let := J.add M
  let := J.fAdd
  apply J.detect
  intro x no
  change 𝟙 (J.F.obj ((L.obj M).obj (V x))) = 0
  rw [← J.F.map_id,J.outside M x no,J.F.map_zero]

theorem full (M N : A) : FullAt (V 0) (J.action.χ M) (J.action.χ N) :=
  FullAt.of_evaluation L J.action.χ J.action.maps J.action.ff M N

/-- On composing an even object with two elementary horizontal arrows,
the binary action constraint gives another even translation. -/
def double (M : A) : (L.obj M ⋙ J.F) ⋙ J.B ≅ L.obj (M ⊗ J.T) := by
  let := J.action.invertible
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ J.pair ≪≫ asIso (μ L M J.T)

theorem double_compat (M : A) :
    Factors.Compatible (J.double M).hom (joinIso (joinIso (J.action.χ M) J.φ) J.β)
      (J.action.χ (M ⊗ J.T)) :=
  (Factors.Compatible.associate _ _ _).comp
    ((J.compatible.left _).comp (J.action.binary M J.T))

theorem odd_full (M : A) :
    FullAt (V 0) (joinIso (J.action.χ M) J.φ) (joinIso (J.action.χ M) J.φ) :=
  FullAt.odd J.adj J.cap ((J.full M _).target_iso (j := J.double M) (J.double_compat M))

/-- Image of one odd horizontal step. -/
structure Branch (J : Corner g u L) (M : A) (w : Vertex) where
  Y : C ⥤ C
  ψ : G ⋙ Y ≅ Y ⋙ G
  piece : Piece (joinIso (J.action.χ M) J.φ) ψ
  iso : Y.obj (V 0) ≅ V w

variable [IsIdempotentComplete C]

def branch (i : Fin 7) (hi : i = 1 ∨ i = 2 ∨ i = 4) (w : Vertex)
    (a : Fin (Forward.d (Fin.castLE (by decide : 7 ≤ 28) i) w)) :
    Branch J (u i) w := by
  let e := J.F.mapIso (J.label i hi)
  let r := J.hA.into _ _ a ≫ e.inv
  let t := e.hom ≫ J.hA.out _ _ a
  have eq : r ≫ t = 𝟙 _ := by
    simp only [r,t,Category.assoc,Iso.inv_hom_id_assoc,J.hA.dual,ite_true]
  apply Classical.choice
  obtain ⟨Y,ψ,⟨p⟩,⟨b⟩⟩ := Connection.image (J.odd_full (u i)) (J.odd_detect (u i)) r t eq
  exact ⟨Y,ψ,p,b⟩

namespace Branch
variable {J : Corner g u L} {M : A} {w : Vertex} (b : Branch J M w)

def above : Endpoint V w (joinIso (J.action.χ M) J.φ) b.ψ :=
  ⟨b.iso,b.piece.lifting (J.odd_full M) (J.odd_detect M)⟩

def below (j : Fin 7) (hj : j = 1 ∨ j = 2 ∨ j = 4) : Endpoint V (Fin.castLE (by decide : 7 ≤ 28) j)
    (joinIso b.ψ J.β) (J.action.χ (u j)) :=
  ⟨J.label j hj, SplitsAt.of_full
    ((b.piece.append J.β).target
      ((J.full _ _).target_iso (j := J.double M) (J.double_compat M)))
    ((b.piece.append J.β).source
      ((J.full _ _).source_iso (j := J.double M) (J.double_compat M)))
    (J.even_detect _).faithful⟩

end Branch

/-- An additive linear translation equipped with its crossing. -/
structure Arrow (G : C ⥤ C) where
  obj : C ⥤ C
  add : obj.Additive
  lin : obj.Linear ℂ
  χ : G ⋙ obj ≅ obj ⋙ G

def even (i : Fin 7) : Arrow G :=
  ⟨L.obj (u i),J.add (u i),J.lin (u i),J.action.χ (u i)⟩

def Branch.arrow {J : Corner g u L} {M : A} {w : Vertex} (b : Branch J M w) : Arrow G := by
  let := J.add M
  let := J.lin M
  let := J.fAdd
  let := J.fLin
  exact ⟨b.Y,b.piece.additive,b.piece.linear ℂ,b.ψ⟩

def step15 : Branch J (u 2) 15 := J.branch 2 (by decide) 15 ⟨0,by decide⟩
def step18 : Branch J (u 1) 18 := J.branch 1 (by decide) 18 ⟨0,by decide⟩

/-- Number only the translations used along the two root paths.
The unused tags can carry the elementary translation. -/
def tag (i : Vertex) : Arrow G :=
  if i = 15 then J.step15.arrow else
  if i = 18 then J.step18.arrow else
  if h : i.val < 7 then J.even ⟨i.val,h⟩ else
  ⟨J.F,J.fAdd,J.fLin,J.φ⟩

/-- Both odd images and all five root lifting properties follow from
the single even action and the elementary adjunction. -/
def system : System g where
  basis := J.basis
  L i := (J.tag i).obj
  add i := (J.tag i).add
  lin i := (J.tag i).lin
  κ i := (J.tag i).χ
  B := J.B
  bAdd := J.bAdd
  bLin := J.bLin
  β := J.β
  hA := J.hA
  hB := J.hB
  cA := J.cA
  cB := J.cB
  cellsA := J.cellsA
  cellsB := J.cellsB
  to2 := ⟨J.label 2 (by decide),SplitsAt.of_iso J.pair J.compatible
    (SplitsAt.of_evaluation L J.action.χ J.action.maps J.action.ff J.T (u 2))⟩
  to15 := J.step15.above
  to1 := J.step15.below 1 (by decide)
  to18 := J.step18.above
  to4 := J.step18.below 4 (by decide)

/-- Identification with the regular component at X6. -/
def regular6 : Connection.Regular ℂ (J.system.κ 1) (V 0) (u 1) :=
  J.action.regular (u 1)

/-- Identification with the regular component at X5. -/
def regular5 : Connection.Regular ℂ (J.system.κ 4) (V 0) (u 4) :=
  J.action.regular (u 4)

end Corner
end CatLib.MoritaClassification.Horizontal
