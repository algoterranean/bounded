# Cycle 1071: actual binary carrier and exact PCM old-language projection
Pinned Lean 4.26.0, four owner-clean modules / 33 named theorems, no sorryAx. Frozen for independent audit.

The actual binary carrier is TCar U g .str, the genuine canonical string quotient of the represented PCM source (not the full ambient binary ultraproduct). BRep U g f means that the canonical bits of the coordinate natural f are source-represented. bqrep_eq proves exact equality modulo the actual source Large filter; bchoose_rep/bchoose_eq give represented coordinates for every carrier object. Number projection is the actual oldModel.length, and string projection is identity. Both are onto: unary number names already encode all-ones strings of exactly their numeric lengths.

Every represented unary number has an actual canonical binary magnitude in this same carrier. PaperIIBinaryMagnitude1071 builds a literal bounded old-language predicate using the validated Cook–Nguyen bounded exponent graph and positive quotient parity. It proves exact standard raw-bit agreement and supplies the actual formed CN compWitness, bounded by the given unary number. Thus magnitude_represented is an actual closure theorem in CNClosed not a claim that every polynomial-size coordinate choice is source representable. Magnitude is injective, and commutes exactly with the chosen unary quotient representatives.

PaperIIBinaryStructure1071 interprets all intrinsic binary PV Code symbols via the represented coordinate closure hypothesis BClosed U g, provides exact func_coord and le_coord, and uses the source string carrier directly. This structure does not assume BClosed follows from arbitrary output size bounds; the separate actual compiled-CN closure proof from the other agent is required.

PaperIIBinaryBridge1071.bridge U g cl C is the complete actual BinaryPVLiteralGrammar.Bridge from the intrinsic binary structure to the actual PCM oldModel under CNClosed and BClosed. Its fields prove onto both sorts, injective magnitude and string maps, exact zero/one, length of encoded numbers and strings, addition/multiplication, order and BIT. All use actual source coordinate identities, no assumed old formula oracle. Consequently the previously checked recursive literal compiler theorem applies to every actual old formula in this specific representation. The standard bridge and actual source bridge use the same literal closed compiler image; this is not an assertion of all standard-equivalent formulations.

Source axiom soundness (especially sharp induction) and actual BClosed derivation belong to the coordinated companion modules. Endpoint theorem assembled by root separately from this bridge. No claim of arbitrary bounded induction or full ambient choice in the source hull.

Files:
- PaperIIBinaryCarrier1071.lean (8 named)
- PaperIIBinaryMagnitude1071.lean (10)
- PaperIIBinaryStructure1071.lean (2)
- PaperIIBinaryBridge1071.lean (13)
