"""Export the Frobenius proof and its dependencies and check them outside the elaborator."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[2]
THEOREMS = (
    "configuration_integrality", "braid_comparison", "remaining_center_braids",
    "mixed_braids", "ordered_weights", "five_periods",
    "disk_detection", "disk_rigidity", "proposition41",
    "theorem11", "theorem11_intrinsic", "divisibility",
    "pure_braids", "braid_splitting", "corollary45",
    "central_bounds", "theorem11_full", "one_isaacs",
    "proposition91", "corollary13_basedRing", "corollary13_quasiHopf",
    "kaplanskySixth", "corollary13_module", "quasiHopf_frobeniusType",
    "hopf_frobeniusType", "simple_degree_dvd", "strong_of_pseudoUnitary",
    "theorem12", "local_module", "corollary102",
    "local_module_pseudoUnitary", "theorem14_pseudoUnitary", "integer_quotient",
    "theorem14", "equation1_2", "equation10_6_integral",
    "corollary10_7_simple", "prepared_pentagon", "finite_pentagon",
    "prepared_fan", "finite_fan", "finite_boundary",
    "ordered_boundary_of_exceptional", "remaining_of_exceptional",
    "prepared_iff", "transportable_pentagon", "periodic_pentagon",
    "rigid_pentagon", "rigid_fan", "rigid_boundary",
    "adjoint_of_failure", "remaining_of_aperiodic",
    "uniform_ordered", "recurrent_chambers", "chambers_at_place",
    "uniform_sections", "uniform_diagonal",
    "infinite_fan_traces", "infinite_face_traces", "infinite_number_traces",
    "number_pentagon_iff", "remaining_numbers_iff", "remaining_discrete_iff",
    "ordered_discrete_iff",
    "matrix_degree_dvd", "simple_degree_dvd_charZero",
    "kaplanskySixth_charZero", "frobeniusType_charZero",
    "quasi_matrix_degree_dvd", "corollary13_module_charZero",
    "corollary13_charZero", "quasiHopf_frobeniusType_charZero",
    "norm_divisibility_charZero", "theorem11_charZero",
    "infinite_edge_traces", "infinite_pentagon_traces",
    "pentagon_discrete_iff", "braid_splitting_charZero",
    "finite_index_braids_charZero", "colored_braids_charZero",
    "colored_subgroup_charZero", "braid_spectrum_charZero",
    "colored_spectrum_charZero", "colored_lattice_charZero",
    "corollary45_charZero", "one_isaacs_charZero",
    "weak_dimension_charZero", "corollary13_basedRing_charZero",
    "simple_dimension_dvd_charZero", "based_degree_dvd_charZero",
    "quasi_degree_via_table",
    "abelian_boundary", "abelian_pentagon",
    "mixed_fan", "interpolable_fan",
    "interpolable_boundary", "interpolable_at_place",
    "mixed_sections", "Tripod.Realized.finite",
    "testing_tower", "all_lengths_of_three_point",
    "pentagon_tests_of_three_point", "remaining_boundary_of_three_point",
    "universal_sections_of_three_point", "ordered_of_three_point",
    "Tripod.third_cusp", "Tripod.raised_product",
    "Tripod.Realized.line", "Tripod.cusp_powers",
    "Tripod.marked_exponent", "Tripod.lift_at_roots",
    "Tripod.arithmetic_power", "Tripod.near_cusps",
    "arithmetic_tower", "all_lengths_of_simple_traces",
    "pentagon_tests_of_simple_traces", "remaining_boundary_of_simple_traces",
    "universal_sections_of_simple_traces", "ordered_of_simple_traces",
    "point_density", "simple_of_points",
    "all_lengths_of_points", "ordered_of_points",
    "Modular.representatives", "Modular.vanishing",
    "Modular.support", "Modular.fixed_degree",
    "Modular.values", "Modular.hecke_integral",
    "Modular.coefficients", "Modular.trace_integral",
    "Modular.points", "Modular.closed_points",
    "Modular.all_lengths", "Modular.ordered",
    "inertial_relations", "finite_branch",
    "Branch.unit_separates", "Branch.unit_above",
    "Branch.quotient_root", "Branch.unramified_root",
    "Branch.power_fixed", "Branch.inertial_unit",
    "Branch.size", "Branch.separate",
    "Branch.isolate", "LocalFactors.at_puncture",
    "LocalFactors.all_ranks", "LocalFactors.unipotent",
    "LocalFactors.unipotent_iff",
    "FiniteTame.tame", "CurveTame.of_inertia",
    "CurveTame.wildFree", "LocalFactors.transfer_tame",
    "LocalFactors.transfer_tame_rank",
    "controlled_tame", "CurveMap.primary",
    "CurveMap.lift_inertia", "CurveMap.tame_quotient",
    "CurveMap.test", "CurveMap.unipotent",
    "CurveMap.tame", "slicing_of_tame",
    "affine_tame_companion",
    "marked_tower", "marked_curve",
    "cover_weights_off", "galois_lower_local",
    "galois_local_weight",
    "pro_prime_iff", "inertia_spans",
    "inertia_generator", "LocalFactors.fixed_at",
    "cover_weights_degree", "primary_error_at",
    "galois_lower_at", "galois_weight_at",
    "galois_parabolic", "galois_is_local",
    "galois_weight_iff_local",
    "local_on_image", "affine_local_weight",
    "below_of_affine_rigidity", "ParabolicCurves.rigid",
    "affine_rigidity_transfer",
    "full_rigidity_transfer",
    "tame_exponent", "ComplexPoints.tame_refinement",
    "ComplexPoints.tame_braid_comparison", "full_tame_companion",
    "marked_system", "marked_input",
    "esnaultGroechenig_of_tame",
    "ComplexPoints.marked_monodromy", "ComplexPoints.marked_tame_refinement",
    "ComplexPoints.marked_tame_braid",
    "Line.linear_uniformizer", "Line.origin_small",
    "Line.primitive_collision", "label_coordinates",
    "turn_model", "prescribed_tame",
    "geometric_residue", "degree_drop",
    "constant_regular", "clean_place",
    "covered_line", "kernel_cosets",
    "ordered_line", "ordered_degrees",
    "ordered_frobenius", "ordered_detection",
    "marked_curves", "tame_geometry",
    "eventually_tame", "quasi_integrality",
    "twist_integrality", "esnaultGroechenig",
    "Synchronous.geometric_twist", "Synchronous.classes",
    "Synchronous.geometric_classes", "Synchronous.prescribe",
    "same_degree_density", "simple_of_bounded",
    "all_lengths_of_bounded", "ordered_of_bounded",
    "Modular.hecke_translates", "Modular.hecke_residue",
    "Modular.hecke_zero", "Modular.hecke_level",
    "Modular.constant_probe", "Modular.average_residue",
    "Modular.average_lift", "Modular.cusp_of_averages",
    "Modular.block_adelic", "Modular.block_nonzero",
    "Modular.block_formula", "Modular.block_levels",
    "Modular.block_hecke", "Modular.central_shift",
    "Modular.cusp_columns", "Modular.tested_cusp",
    "Modular.test_blocks", "Modular.test_rank",
    "Modular.eigenvalue_bound", "Modular.weaker",
    "Modular.weak_bound", "Modular.weak_finite",
    "Modular.weak_bounded", "Modular.weak_all_lengths",
    "Modular.weak_ordered",
    "Modular.MirabolicPair.deep", "Modular.MirabolicPair.form",
    "Modular.Specialization.hecke", "Modular.Specialization.equal.scale",
    "Modular.Compares.approx", "Modular.Compares.realizes",
    "Modular.Specialization.finsum", "Modular.whittaker_zero",
    "Modular.series_integral", "Modular.translated_term",
    "Modular.reduced_whittaker", "Modular.Specialization.root_ne_one",
    "Modular.reduced_nonzero", "Modular.specialized_form",
    "Modular.schur_mem", "Modular.LaurentData.spherical",
    "Modular.kap_integral", "Modular.normalized_test",
    "Modular.LocalComparison.form",
    "Modular.Specialization.multiset_sum", "Modular.Place.pow_mem",
    "Modular.finite_twists", "Modular.twist_integral",
    "Modular.hC_linear", "Modular.twisted_linear",
    "Modular.Lifts.det", "Modular.Place.square_root",
    "Modular.Lifts.integral", "Modular.Lifts.realizes",
    "Modular.Compared.bound", "Modular.comparison_bound",
    "Modular.comparison_ordered",
    "Modular.lift_kernel", "Modular.large_residue",
    "Modular.series_cardinality", "Modular.place_at",
    "Modular.place_over", "Modular.compatible_place",
    "Modular.cover_degrees", "Modular.conjugator",
    "Modular.product_step", "Modular.transport_conjugate",
    "Modular.inert_conjugate", "Modular.standard_step",
    "Modular.point_step", "Modular.point_conjugate",
    "Modular.augmented_card", "Modular.transport_det",
    "Modular.augmented_prod", "Modular.augmented_sum",
    "Modular.augmented_eq", "Modular.Specialization.multiset_prod",
    "Modular.normalized_lifts", "Modular.parameters_exists",
    "Modular.Parameters.lifts", "Modular.Parameters.augmented",
    "Modular.compare_parameters",
    "Modular.frame_family", "Modular.frameFamily",
    "Modular.FrameFamily.coprime", "Modular.auxiliary",
    "Modular.Auxiliary.compared", "Modular.Auxiliary.finite",
    "Modular.residue_comparisons", "Modular.residue_all_lengths",
    "Modular.residue_ordered",
    "Modular.Specialization.mem_order", "Modular.Specialization.first_val",
    "Modular.Specialization.equal_of_congruent", "Modular.roots_polynomial",
    "Modular.in_series_order", "Modular.Parameters.integral",
    "Modular.Parameters.polynomial", "Modular.tame_open",
    "Modular.Parameters.finite_data", "Modular.FiniteComparison.local_test",
    "Modular.FiniteTests.residue", "Modular.finite_residue",
    "Modular.finite_all_lengths", "Modular.finite_ordered",
    "Modular.rank_one_uniform", "Modular.determinant_congruence",
    "Modular.finite_twisting", "Modular.FrameFamily.uniform_twisting",
    "Modular.residue_integral", "Modular.Compatible.scalars",
    "Modular.FrameFamily.geometric_twist", "Modular.FrameFamily.twisted_terms",
    "Modular.PieriValues.unique", "Modular.Specialization.coefficient",
    "Modular.Specialization.pieri", "Modular.Specialization.last_unit",
    "Modular.Specialization.schur", "Modular.spherical_congruent", "Modular.coset_congruent",
    "Modular.Place.power_in_order", "Modular.Place.twist_in_order",
    "Modular.Place.laurent", "Modular.Specialization.factors_twist",
    "Modular.Specialization.proportional", "Modular.Place.nonzero_lift",
    "Modular.compare_pairs", "Modular.LiftedPair.transfer", "Modular.PairTests.residue",
    "Modular.pair_residue", "Modular.pair_ordered", "Modular.pair_pentagon", "Modular.pair_boundary",
)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--work", type=Path, required=True,
                        help="work directory from a successful check.py --keep")
    parser.add_argument("-j", "--jobs", type=int, default=4, help="workers per external checker")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    work = args.work.resolve()
    path = (work / "gln-full.leanpath").read_text(encoding="utf-8").rstrip("\n")
    env = dict(os.environ, LEAN_PATH=path, LEAN_ABORT_ON_PANIC="1")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
    tools = Path(prefix) / "bin"
    names = [f"CatLib.Frobenius.Gln.{name}" for name in THEOREMS]

    with TemporaryDirectory(dir=work) as tmp:
        export = Path(tmp) / "proof.ndjson"
        print(f"Exporting {len(names)} results with their dependencies", flush=True)
        with export.open("wb") as out:
            subprocess.run([tools / "leanexport", "integrations.gln.ModuleCategories",
                            "integrations.gln.PentagonVariations",
                            "integrations.gln.WeakDimensions",
                            "integrations.gln.MixedCohomology",
                            "integrations.gln.ModularAutomorphy",
                            "integrations.gln.SameDegreeDensity",
                            "integrations.gln.WeakMatching",
                            "integrations.gln.NonvanishingReduction",
                            "integrations.gln.ResidueComparison",
                            "integrations.gln.ComparisonCriterion",
                            "integrations.gln.CompatiblePlace",
                            "integrations.gln.FrobeniusLifts",
                            "integrations.gln.ResidueTests",
                            "integrations.gln.PairTests",
                            "integrations.gln.CompanionUnipotence",
                            "integrations.gln.TameCompanions",
                            "integrations.gln.AffineTameness",
                            "integrations.gln.ParabolicCurve",
                            "integrations.gln.TameEigenclasses",
                            "integrations.gln.TameRigidityTransfer",
                            "integrations.gln.FullRigidityTransfer",
                            "integrations.gln.TameGeometry",
                            "integrations.gln.TameMarkings",
                            "integrations.gln.PrescribedTame",
                            "integrations.gln.QuasiIntegrality",
                            "integrations.gln.BraidLattices",
                            "integrations.gln.QuasiHopfDegrees", "--", *names],
                           check=True, env=env, cwd=ROOT, stdout=out)
        if not export.stat().st_size:
            raise RuntimeError("empty Lean export")

        # Both checkers consume the same proof terms. Neither loads project oleans.
        print("Checking with Con-Ron", flush=True)
        subprocess.run([tools / "con-ron", "--verified", f"--jobs={args.jobs}", export],
                       check=True, cwd=ROOT)
        print("Checking with Nanoda", flush=True)
        config = Path(tmp) / "nanoda.json"
        config.write_text(json.dumps({
            "export_file_path": str(export),
            "use_stdin": False,
            "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
            "unpermitted_axiom_hard_error": True,
            "num_threads": args.jobs,
            "nat_extension": True,
            "string_extension": True,
            "pp_to_stdout": True,
            "print_axioms": True,
            "print_success_message": True,
        }), encoding="utf-8")
        subprocess.run([tools / "nanoda_bin", config], check=True, cwd=ROOT)
        print("Both checkers accepted the export", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
