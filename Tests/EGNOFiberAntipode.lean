import CatLib.TensorCategory.Reconstruction.Antipode

open CategoryTheory CatLib.FiberEnd

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [RightRigidCategory C]

example : End F →ₗ[k] End F := antipode k F

#check antipode
#check antipode_evaluation
#check antipode_coevaluation
#print axioms eq_of_evaluation
#print axioms eq_of_coevaluation
#print axioms antipodeComponent
#print axioms map_evaluation_naturality
#print axioms antipodeComponent_naturality
#print axioms antipode
#print axioms antipode_evaluation
#print axioms antipode_coevaluation
