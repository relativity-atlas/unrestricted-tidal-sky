Ancillary files for the paper 'The Unrestricted Tidal Sky'.

Each folder holds one stand-alone script (Python 3 with SymPy only, exact arithmetic throughout), the JSON file
the script writes, and a README.txt (groebner-basis-one-additions also holds the certificate data the script reads). Every script defines its objects (metric, frame, the quantities of the
statement) from what the paper states, with the paper's text quoted in comments, computes the stated value and
compares it exactly with the value written in the paper. Where the paper leaves a convention open, the script
states its choice in a comment. Where a sign convention decides the printed values (bianchi-ix and
bivector-divergences), every combination of the signs was tried and the script runs in the one class of
conventions that reproduces all printed values; its README states that convention in one sentence. Where a script
spells out a definition in its own words (teukolsky-route-differences, mass-wave-row, mass-wave-source, trial-reading-twist,
wave-sources-spin-and-wave), its comments mark it as "definition used" and its README lists it.

The folder bianchi-ix holds one script, which checks the four statements of one paragraph in one run.

The reference runs were made with Python 3.13 or 3.12 and SymPy 1.14, as each folder states.

To run a script, change into its folder and type: python3 <script>.py

Folders:

accelerating-witnesses/  the two accelerating type-D vacuum events: metric, tetrad and every printed value
bianchi-ix/  diagonal vacuum Bianchi IX: rank of DY, DY(v) and the derivative of psi-double-dot, the two determinants
bivector-divergences/  divergences of the principal bivector and of its dual on Kerr
bridge-families/  the two analytic families with the same Weyl tensor at the marked event: frame, shear entries, bending and shear rows
central-wave-trace-rate/  normal rate of the wave trace of the central Weyl scalar
charged-spin-reading/  spin reading on the charged (A)dS branch
first-variation-witness/  first variation of the shear-derivative combination on a vacuum family through Kerr
gowdy-extremes/  defining relation of the two Gowdy extremes
gowdy-rate-recovery/  the two Gowdy rates recover both characteristic derivatives
gowdy-source-remainder/  lower-order remainder of the Gowdy source at the marked event
groebner-basis-one/  exact elimination over the rationals whose ideal has Groebner basis one
groebner-basis-one-additions/  explicit certificate for the elimination of groebner-basis-one
kasner-mass-reading/  mass reading on a Kasner metric
mass-wave-row/  the mass x wave row of the source table and the mixed Einstein component
mass-wave-source/  mass x wave second-order source of the lower extreme equation on the Robinson-Trautman wave
matched-kerr-gradients/  a plane-exchanged vacuum event and a matched Kerr event share w and all gradient products
minor-determinant/  determinant of the 13 x 13 minor of the linearized Ricci identities
regularity-tensor/  the regularity tensor Q(e, e) on a vector
robinson-trautman-control/  strict type-II Robinson-Trautman control: spin coefficients, Weyl scalars, Bianchi residual
robinson-trautman-wave/  first-order lower extreme of the Robinson-Trautman quadrupole wave
sky-shear-difference/  shear difference of two formal first jets with the same quartic
teukolsky-route-differences/  signed differences between the eliminated Teukolsky expressions and the projected Weyl operator
trial-reading-twist/  trial reading and imaginary twist on the charged accelerating chart
wave-sources-spin-and-wave/  spin x wave and wave x wave rows of the source table
wave-trace-rate/  normal rate of the wave trace on the static strict type-I seed
