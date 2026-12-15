"""Path tensors for the connection calculations of sections 5 and 8.

Use the certificates directory at revision
06791ddc0b73d60a93c07a86489a0de0fbd4b919 of
https://github.com/sebastienpalcoux/morita-fib-hecke-a3.
"""
from math import lcm
from fractions import Fraction
import json
from pathlib import Path
import sys

source = Path(sys.argv[1]) / "certificates"
sys.path.insert(0, str(source))
from algebra_witness import DoubleCrossing, Matrix, simple_crossing
from algebra_x5 import transport

paths = {6: (0,21,2,22,1), 5: (0,21,2,22,1,25,4)}


def inputs(which):
    graph, simple = simple_crossing()
    if which == 5:
        forward = graph.elementary([*range(7), *range(21,28)])
        backward = graph.elementary(range(7,21))
        for edge, vertex in ((forward,18), (backward,4)):
            ext = graph.append(simple, edge)
            simple = graph.restrict(ext,graph.propagate(ext,0,{vertex:1}))
        T = [Matrix.eye(2)[i,:] for i in range(2)]
    else:
        T = [Matrix.zeros(1,19) for _ in range(2)]
        table = json.loads((source/"algebra_coefficients.json").read_text())
        for j, (den,*nums) in enumerate(table["denominator_and_numerators"]):
            for i,row in enumerate(T):
                row[0,j] = Matrix.scalar([Fraction(x,den) for x in nums[i*4:i*4+4]])
    path = paths[which]
    cap = Matrix.eye(1)
    tri = {path[-1]: T}
    dbl = DoubleCrossing(graph,simple)
    F, K = {}, {}
    for step,x in enumerate(path):
        if step:
            tri, cap = transport(dbl,path[step-1],x,tri,cap,path[-1])
        for y, rows in sorted(tri.items()):
            for j, cols in dbl.slices(x,y):
                for i, row in enumerate(rows):
                    F[i,x,y,j] = row[:,cols]
        for j,cols in dbl.slices(x,x):
            K[x,j] = cap[:,cols]
    D,E = {}, {}
    for x,z in sorted(simple.direct):
        out, inc = dbl.parts[x,z]
        for j,o in out.items():
            for v,t in inc.items():
                D[x,j,v,z] = simple.direct[x,z][o,t]
                E[x,j,v,z] = simple.inverse[x,z][t,o]
    return simple.dim,D,E,F,K


def denominator(values):
    return lcm(*(v.den for v in values))
