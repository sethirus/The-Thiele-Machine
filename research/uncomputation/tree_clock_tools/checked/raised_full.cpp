// The correction extractor for a full-supply menu. It is raised_rows.cpp
// with the search's full-supply switch on, so a finish board that has no
// address is skipped, as in `visit_search --full-supply`, instead of being
// an error. Coq rules such boards out separately: the indexing proof
// covers the blank board and every legal successor in the stock.
#include "raised_rows.cpp"
static const bool full_menu = (full_supply = true);
