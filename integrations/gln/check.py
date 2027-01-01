"""Check the optional gln proof in a separate directory. See README.md."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
import hashlib
import heapq
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
from tempfile import TemporaryDirectory
from time import monotonic

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVISION = "9924a353b78b2920c20fdf585ae0e302d6206451"
PATCH = HERE / "lean435.patch"
PACK = HERE / "PackMathlib.lean"
PREFIX = "AnabelianGeometry.Foundations."
INTERFACES = [
    PREFIX + "Statements.PurityGLn.GaloisSide",
    PREFIX + "FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact",
]
DENSITY = PREFIX + "GaloisRepresentations.TraceUniqueness.Chebotarev"
LANGLANDS = PREFIX + "GaloisRepresentations.Purity.MainTheorems"
BRAIDS = "AnabelianGeometry.GrothendieckTeichmuller.Assembly.GrothendieckTeichmuller.Main"
LOCAL = [
    PREFIX + "LocalFields.PadicComplex.Main",
    PREFIX + "LocalFields.FrobeniusLift.OnRootsOfUnity",
    PREFIX + "LocalFields.FrobeniusLift.ResidueTorsion",
]
BRAID_CLIENTS = [
    "BraidWords", "TeichmullerPairs", "CyclotomicAction", "BraidAction",
    "BraidPermutation", "ColoredAction", "BraidFrobenius",
]
SERRE = "AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ProjectiveSpaceCech.SerreVanishing"
RIEMANN = "AnabelianGeometry.RiemannExistence.Assembly.Main"
STAGES = {
    "braids": ([BRAIDS], BRAID_CLIENTS),
    "curves": (INTERFACES, ["CurveTransfer", "FunctionFields"]),
    "density": ([DENSITY, *INTERFACES], ["CurveTransfer", "FunctionFields", "Density"]),
    "full": ([LANGLANDS, BRAIDS, SERRE, RIEMANN, *LOCAL], [
        "CurveTransfer", "FunctionFields", "Density", "Rankin",
        "InertiaSums", "InertiaRanks", "InertiaTransfer", "FiniteTame",
        "InertialMonodromy", "FiniteBranchSet", "KummerDirections", "KummerKernels",
        "KummerDepth", "IsolatingCover", "InertiaDimensions", "CompanionUnipotence",
        "CurveTame", "TameCompanions",
        "CurvePoints", "Slicing",
        "Euler", "ZetaGenus", "RankinBounds", "DegreeCurves", "Main",
        "Blocks", "Twist", "Reducible", "Vertical", "CurveTower", "Irreducible", "Geometry",
        "CurveCocycles", "CurveTrace", "TraceFormula", "CurveComparison", "CurveRigidity",
        "ConstantField", "CurveSeries", "OpenWeights", "CurveZeta", "BlockFields",
        "FiberTrace", "FiberWeights", "MixedBounds", "MixedFiber", "CurveWeights",
        "PointCurves", "CurveMoments", "VerticalFamily", "VerticalMoments", "CohomologyTower",
        "SliceCompanions", "FiniteSlicing", "InertiaDescent", "GaloisDegree",
        "FrobeniusCover", "CurveBaseChange", "CurvePure", "CoverAgreement", "RamifiedFrobenius",
        "PunctureLifts", "TangentialTower", "OpenCompanions",
        "SectionResidues", "TowerResidues", "CurveResidues",
        "GaloisWeights", "CoverWeights", "InertiaPowers", "CurveDuality",
        "GaloisCosets", "DetectingCurves",
        "SphereWeights", "BoundaryWeights", "RigidityGeometry", "Fibrations", *BRAID_CLIENTS,
        "LocalFrobenius", "LocalModels", "BraidLabels", "PrimeSubgroup", "Ordering",
        "MarkedTests", "DiskCurves", "Interpolation", "TowerDensity", "OpenBraidTests",
        "PolynomialCuts", "PolynomialLines", "BranchTests", "FinitePlaces", "LocalKummer",
        "Transverse", "CollisionBranches", "LineDetection", "ColoredTests", "GeometricCharts",
        "GeometricTests", "AffineChebotarev", "AffineSystems",
        "InertiaRelations", "CurveKernels", "CurveSpecialization", "CurvePunctures",
        "ChartCurves", "ChartSystems", "OrderedSystems", "CurveQuotients",
        "ResidueArcs", "RefinedValuations", "DivisorCenters", "DivisorFrobenius",
        "DivisorialKummer", "PointKummer", "GeometricPoint", "GeometricPolynomial",
        "IndicatorDerivative", "PointNeighborhood", "PointVanishing", "PointWeights",
        "ParabolicCurve",
        "TameInertiaGenerator", "InertiaInvariantWeights", "TameEigenclasses",
        "GenericPoint", "GenericMap", "GenericBounds", "CurveBounds", "GenericQuotients",
        "RationalValuation", "FieldProjection", "RationalSection", "PolynomialProjection",
        "DirectImages", "RelativeBounds", "FieldInduction", "StrictCurve",
        "InvariantCurve", "InvariantLines", "FieldInvariants",
        "RelativeSystems", "RelativeCocycles", "RelativeTrace", "RelativeFixed",
        "ProjectionModel", "RelativeSpreading", "RelativeFormula", "RelativeEigenvalues",
        "RelativeWeights", "RelativeMatching", "RelativeComparison", "FieldComparison",
        "OrdersOnCurves", "LineLocations", "MarkedCover", "CurveValues", "SeparatingFunctions", "UnramifiedLift", "FrobeniusOnLines",
        "FiniteGaloisChange", "ConstantLine", "LineRamification", "LineFrobenius", "LineLift", "FiniteLineQuotients",
        "ControlledCompanion", "LineExceptions", "LineSpecialization",
        "WildRestrictions", "CurveInertiaTests",
        "BoundedSystem", "LineCongruence",
        "SegmentCongruence", "PointPairs", "FixedAnchor", "TraceLimits", "GenericLimits", "GenericCongruence",
        "ArcCenters", "ArcRestriction", "ArcIndex", "ArcElements", "ArcTests", "FullCurves",
        "CurveWitness", "CurvePrecision", "CurveTraceClasses", "TraceDescent", "AffineCongruence",
        "AffineTameness", "LocalOnCurveImages", "AffineLocalWeight", "ParabolicDetection", "TameRigidityTransfer",
        "FullRigidityTransfer",
        "AffineCompanion",
        "FullSystems", "BraidComparison",
        "FractionSections", "CechCorrections", "GradedGenerators", "ChartFractions", "BoundedSections", "SerreLifting",
        "SectionRelations", "RationalCorrections", "HighSections", "AlgebraicCharts",
        "LiftedCovers",
        "OpenLifting",
        "ConnectedPoints", "PointExtension", "LiftedMonodromy", "TameMonodromy",
        "DiagonalAtlas", "ColoredMonodromy",
        "BraidMonodromy",
        "IntegralOrders", "LineModels",
        "IntegralPoints", "RefinementMonodromy", "GeometricSurjection",
        "ConfigurationIntegrality",
        "CyclicVanishing", "SimpleNormalization", "NormalizedPurity", "MarkedWeights", "QuotientGap", "CyclicSplitting",
        "MarkedTripod", "TripodCentralizer", "TripodFrobenius",
        "SmallTeichmuller", "MarkedCongruence",
        "TripodConstants", "TripodPlaces", "TripodInertia", "TripodWeights",
        "WordPentagon", "WeightedPentagons",
        "CenterBraids",
        "PencilSurjection",
        "PencilCover", "PencilInertia",
        "PencilPartners", "SpecifiedBraids", "PencilTower", "PencilWords", "PencilChart",
        "OneCusp", "PencilSplitting",
        "ShiftedLetters", "TranslatedAction", "PureIntervals", "OrderedAction",
        "BraidPresentations", "PureProjection", "OrderedProjection", "OrderedChart",
        "OrderedWeights",
        "FrobeniusDivisibility",
        "Consequences", "ModuleCategories",
        "OrderedCohomology",
        "PeriodicCohomology",
        "UniformCohomology",
        "OrderedReorders",
        "NumberFields",
        "Kaplansky", "QuasiHopfDegrees", "FieldDivisibility",
        "PentagonVariations", "BraidLattices", "WeakDimensions",
        "MixedCohomology",
        "ThirdCusp", "CyclotomicCusp", "ThreePointFiniteness",
        "ClosedPointTraces",
        "GeometricTwists", "ChebotarevDegrees", "PrescribedFrobenius", "SameDegreeDensity",
        "ModularRepresentatives", "ModularSupport", "ModularValues", "ModularEigenvalues", "ModularAutomorphy",
        "TameExponent", "TameRefinement", "TameSystems", "MarkedSystems", "TameGeometry",
        "MarkedMonodromy", "TameMarkings",
        "PrimitiveCollision", "DiskModels", "PrescribedTame",
        "LineValuations", "CleanPlaces", "OrderedLines", "LabelDetection", "MarkedCurves", "QuasiIntegrality",
        "HeckeTranslates", "ConstantTermReduction", "VanishingAverages", "ConstantTermBlocks", "BlockHecke", "CuspidalColumns", "HeckeInduction", "HeckeValueBound", "WeakMatching",
        "MirabolicDescent", "HeckeSpecialization", "WhittakerPair", "SpecializedConverse", "SpecializedFourier", "IntegralWhittakerSum", "ReducedWhittakerSum", "NonvanishingReduction",
        "IntegralSchur", "SphericalIntegrality", "ResidueComparison",
        "SpecializedTwist", "ResidueParameters", "ComparisonCriterion",
        "LargeResidue", "SeriesPlace", "CompatiblePlace",
        "WeilConjugators", "WeilTransports", "ClosedPointTransports", "AugmentedRoots", "NormalizedLifts", "FrobeniusLifts",
        "AuxiliaryCharacters", "PrimeFrames", "ResidueTests",
        "SuccessiveReduction", "ParameterCuts", "FiniteGaloisData", "FiniteComparison",
        "CosetTransfer", "FiniteCocycles", "SplitTrace", "CocycleInverses",
        "FrobeniusMatrix", "EulerPolynomial", "DualMatrix",
        "TameTracePowers", "LocalOperators", "LocalPolynomials", "SeriesDeterminants",
        "ReverseFactors", "MatrixRoots", "RingDuality",
        "WildPolynomial", "PolynomialTerms", "TensorCorrections", "JointDuality",
        "FiniteTwisting", "SeriesScalars", "TwistedTerms", "SchurReduction", "SphericalCongruence",
        "DepthTwist", "DepthProportionality", "PairTests",
        "DegreeSeparation", "DegreeColumns", "SpectralEvaluation", "SpectralSamples",
        "SeriesTorus", "SeriesColumns", "SeriesUnfolding",
        "SeriesTests", "CommonTranslate", "SeriesSpan",
        "SeriesComparison", "SeriesCriterion",
    ]),
}
FLAGS = [
    "-j2", "-DautoImplicit=false", "-DmaxHeartbeats=2000000",
    "-DmaxSynthPendingDepth=3", "-DsynthInstance.maxHeartbeats=400000",
    "-DsynthInstance.maxSize=512",
]
# The pinned sources use one import per line. Reject missing local modules.
IMPORT = re.compile(r"^(?:public )?import ([A-Z][^\s]*)", re.MULTILINE)


def output(*args):
    return subprocess.check_output(args, text=True, cwd=ROOT).strip()


def prepare(checkout, src):
    """Read committed objects only. Never patch the user's working tree."""
    if src.is_dir():
        return
    with TemporaryDirectory(dir=src.parent) as temp:
        stage = Path(temp) / "src"
        stage.mkdir()
        cmd = ["git", "-C", checkout, "archive", REVISION, "AnabelianGeometry", "AlgebraicGeometry", "ForMathlib"]
        with subprocess.Popen(cmd, stdout=subprocess.PIPE) as archive:
            with tarfile.open(fileobj=archive.stdout, mode="r|") as files:
                files.extractall(stage, filter="data")
            if archive.wait():
                raise RuntimeError(f"git archive failed. Check that {checkout} contains {REVISION}")
        subprocess.run(["git", "apply", "--unidiff-zero", PATCH], check=True, cwd=stage)
        stage.rename(src)


def module_path(name, ext):
    return Path(*name.split(".")).with_suffix(ext)


def graph(src, roots):
    deps = {}
    frontier = list(roots)
    while frontier:
        name = frontier.pop()
        if name in deps:
            continue
        path = src / module_path(name, ".lean")
        imports = IMPORT.findall(path.read_text(encoding="utf-8"))
        local = {m for m in imports if m.startswith(("AnabelianGeometry.", "AlgebraicGeometry.", "ForMathlib."))}
        unknown = {m for m in imports if m not in local and m.split(".")[0] not in
                   {"Mathlib", "Lean", "Batteries", "Std", "Qq", "Aesop"}}
        if unknown:
            raise RuntimeError(f"unexpected imports in {name}: {unknown}")
        deps[name] = local
        frontier.extend(local)
    return deps


def pack_modules(lean, src, dest, jobs, modules):
    def batch(i):
        subprocess.run([lean, "-j2", "--run", PACK, src, dest, *modules[i:i+500]],
                       check=True, cwd=ROOT)

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(batch, range(0, len(modules), 500)))


def pack_local(lean, paths, dest, jobs, clients):
    """Only compact the CatLib build graph used by these clients, freshly on every run."""
    local = re.compile(
        r"^(?:public |private |meta )?import (?:all )?((?:CatLib|papers|results)(?:\.[\w.]+)?)\b",
        re.MULTILINE)
    sources = [HERE / f"{name}.lean" for name in clients]
    modules = set()
    while sources:
        for m in local.findall(sources.pop().read_text(encoding="utf-8")):
            if m not in modules:
                modules.add(m)
                sources.append(ROOT / module_path(m, ".lean"))
    src = next(p for p in paths if (p / "CatLib").is_dir())
    print(f"Checking {len(modules)} compacted local modules", flush=True)
    pack_modules(lean, src, dest, jobs, sorted(modules))


def pack_mathlib(lean, path, dest, jobs):
    """Reduce the mapping count when running a legacy client on Linux."""
    if dest.is_dir():
        return
    mathlib = next(p for p in path if (p / "Mathlib.olean.private").is_file())
    modules = ["Mathlib"]
    for f in sorted((mathlib / "Mathlib").rglob("*.olean.private")):
        modules.append(".".join(f.relative_to(mathlib).parts).removesuffix(".olean.private"))
    print(f"Checking {len(modules)} compacted Mathlib modules", flush=True)
    with TemporaryDirectory(dir=dest.parent) as temp:
        out = Path(temp) / "mathlib"
        pack_modules(lean, mathlib, out, jobs, modules)
        out.rename(dest)


def compile_module(lean, env, base, lib, logs, name, legacy):
    source = module_path(name, ".lean")
    obj = lib / module_path(name, ".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    marker = obj.with_suffix(".ok")
    marker.unlink(missing_ok=True)
    log = logs / (name + ".txt")
    flags = FLAGS + (["-Dlinter.all=false"] if legacy else [])
    with log.open("w", encoding="utf-8") as handle:
        result = subprocess.run([lean, *flags, "-o", obj, source], cwd=base, env=env,
                                stdout=handle, stderr=subprocess.STDOUT)
    if result.returncode:
        obj.unlink(missing_ok=True)
        raise RuntimeError(f"Lean exited {result.returncode} in {name}. See {log}\n" +
                           log.read_text(errors="replace")[:2000])
    if legacy:
        marker.touch()
    else:
        print(log.read_text(), end="", flush=True)


def build(upstream, compile_one, lib, jobs):
    """Topological build. A missing output forces a rebuild of its dependents."""
    children = {name: [] for name in upstream}
    missing = {name: len(parents) for name, parents in upstream.items()}
    for name, parents in upstream.items():
        for parent in parents:
            children[parent].append(name)

    # Start long dependency chains early.
    depth = {}
    for name in TopologicalSorter(children).static_order():
        depth[name] = 1 + max((depth[t] for t in children[name]), default=0)

    def enqueue(module):
        heapq.heappush(ready, (-depth[module], -len(children[module]), module))

    ready = []
    for name, n in missing.items():
        if not n:
            enqueue(name)
    count = 0
    fresh = set()
    built_at = {}
    last = monotonic()

    def complete(module):
        nonlocal count
        count += 1
        built_at[module] = (lib / module_path(module, ".ok")).stat().st_mtime_ns
        for child in children[module]:
            missing[child] -= 1
            if missing[child] == 0:
                enqueue(child)

    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or running:
            while ready and len(running) < jobs:
                _, _, name = heapq.heappop(ready)
                artifact = lib / module_path(name, ".olean")
                marker = artifact.with_suffix(".ok")
                if (artifact.is_file() and marker.is_file() and fresh.isdisjoint(upstream[name])
                        and marker.stat().st_mtime_ns >= max(
                            (built_at[parent] for parent in upstream[name]), default=0)):
                    complete(name)
                    continue
                fresh.add(name)
                running[pool.submit(compile_one, name)] = name
            if not running:
                break
            done, _ = wait(running, return_when=FIRST_COMPLETED)
            for task in done:
                task.result()
                complete(running.pop(task))
            if monotonic() - last > 60:
                print(f"Checked {count}/{len(upstream)} gln modules", flush=True)
                last = monotonic()
    if count != len(upstream):
        raise RuntimeError("cycle in gln imports")
    print(f"Checked {count} gln modules, compiled {len(fresh)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--checkout", type=Path, help="gln clone containing the pin")
    parser.add_argument("--work", type=Path, help="private build directory")
    parser.add_argument("--stage", choices=STAGES, default="full")
    parser.add_argument("-j", "--jobs", type=int, default=4, help="parallel Lean processes")
    parser.add_argument("--pack", action=argparse.BooleanOptionalAction, default=None,
                        help="compact Mathlib and local modules for legacy imports on Linux")
    parser.add_argument("--keep", action="store_true",
                        help="save the import path and local cache for downstream files")
    parser.add_argument("--targets", action="store_true",
                        help="print the Lake imports of the selected clients and exit")
    args = parser.parse_args()
    roots, clients = STAGES[args.stage]
    if args.targets:
        targets = set()
        for client in clients:
            source = (HERE / f"{client}.lean").read_text(encoding="utf-8")
            targets.update(re.findall(
                r"^import ((?:CatLib|Mathlib|papers|results)\.[\w.]+)$", source, re.MULTILINE))
        print(*sorted(targets), sep="\n")
        return
    if not args.checkout or not args.work:
        parser.error("--checkout and --work are required to build the integration")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    work = args.work.resolve()
    if work.is_relative_to(ROOT) or work.is_relative_to(args.checkout.resolve()):
        parser.error("choose a work directory outside both checkouts")
    if args.pack is None:
        limit = Path("/proc/sys/vm/max_map_count")
        args.pack = limit.exists() and int(limit.read_text()) < 100_000
    search = output("lake", "env", "printenv", "LEAN_PATH")
    paths = [(ROOT / p).resolve() for p in search.split(os.pathsep) if p]
    lean = Path(output("lean", "--print-prefix")) / "bin" / "lean"
    key = hashlib.sha256()
    for file in (ROOT / "lake-manifest.json", ROOT / "lean-toolchain", PACK):
        key.update(file.read_bytes())
    key.update(output(lean, "--version").encode())
    packed = work / ("mathlib-" + key.hexdigest()[:20])
    key.update(REVISION.encode())
    key.update(PATCH.read_bytes())
    key.update(repr((FLAGS, args.pack)).encode())
    base = work / ("gln-" + key.hexdigest()[:20])
    src, lib, logs = (base / d for d in ("src", "lib", "logs"))
    for d in (lib, logs):
        d.mkdir(parents=True, exist_ok=True)
    prepare(args.checkout.resolve(), src)
    deps = graph(src, roots)
    print(f"{len(deps)} modules in the {args.stage} build at {base}", flush=True)
    if args.pack:
        pack_mathlib(lean, paths, packed, args.jobs)

    def environment(modular):
        cache = [] if modular or not args.pack else [packed]
        imports = os.pathsep.join(map(str, [lib, *cache, *paths]))
        return dict(os.environ, LEAN_PATH=imports)

    classic, modular = environment(False), environment(True)

    def upstream(name):
        env = modular if name.startswith("ForMathlib.") else classic
        compile_module(lean, env, src, lib, logs, name, True)

    build(deps, upstream, lib, args.jobs)
    with TemporaryDirectory(dir=base) as tmp:
        local = Path(tmp) / "local"
        if args.pack and args.stage == "full":
            pack_local(lean, paths, local, args.jobs, clients)
            classic["LEAN_PATH"] = str(local) + os.pathsep + classic["LEAN_PATH"]
        for client in clients:
            name = f"integrations.gln.{client}"
            compile_module(lean, classic, ROOT, lib, logs, name, False)
            print(f"Checked {name}", flush=True)

        if args.keep:
            # Publish the fresh local cache only after all client proofs pass.
            search = classic["LEAN_PATH"].split(os.pathsep)
            if local.is_dir():
                saved = base / f"{args.stage}-local"
                if saved.exists():
                    saved.rename(Path(tmp) / "previous")
                local.rename(saved)
                search[0] = str(saved)
            path = work / f"gln-{args.stage}.leanpath"
            pending = Path(tmp) / "leanpath"
            pending.write_text(os.pathsep.join(search) + "\n", encoding="utf-8")
            pending.replace(path)
            print(f"Saved LEAN_PATH for downstream Lean files in {path}", flush=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
