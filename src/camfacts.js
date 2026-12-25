// ---- More about one camellia, read out of its description in the register ----
// The descriptions are English prose by many authors, so only clear phrases count. What isn't clear is left out.
const camFacts = (() => {
  // Text up to the end of the sentence. The point after an initial or "Dr" doesn't end it.
  const bit = "(?:\\b(?:[A-Z]|Dr|Mrs?|Ms|Prof|St|Mt|Jr|Sr|Inc|Co|Ltd|Messrs|Rev|Col|Capt|Gen)\\.|[^.;:])";
  const find = (text, words, flags = "") => (text.match(new RegExp(words, flags)) || [])[1] || "";
  const cut = (s, words) => s.split(new RegExp("\\s(?:" + words + ")(?![\\w'-])"))[0].replace(/^[\s,]+|[\s,]+$/g, "");
  const GROWTH = { upright: "u", erect: "u", spreading: "s", open: "o", compact: "c", dense: "d", bushy: "b", pendulous: "p", weeping: "p", drooping: "p", vigorous: "v", strong: "v", slow: "l", rapid: "r", fast: "r", average: "m", medium: "m", low: "w", dwarf: "w", tall: "t" };
  const kind = Object.keys(GROWTH).join("|");
  const growth = text => {
    const found = [];
    for (const s of text.split(/[.;](?=\s|[A-Z])/)) {
      for (const m of s.matchAll(new RegExp("((?:\\b(?:" + kind + ")\\b(?:,? (?:and|to|but|yet|or|somewhat|rather|very|slightly|moderately|fairly) |, | )?)+)(?:rate of |in )?(?=growth|growing|growers?\\b|habit|plant\\b|bush\\b|shrub\\b|rate\\b)|(?:growth|habit|plant|bush|shrub)[,:]?(?: \\w+){0,4}? ((?:\\b(?:" + kind + ")\\b(?:,? (?:and|to|but|yet|or|somewhat|rather|very|slightly|moderately|fairly) |, | )?)+)", "gi")))
        for (const w of (m[1] || m[2]).toLowerCase().matchAll(new RegExp("\\b(" + kind + ")\\b", "g"))) {
          // "medium" and "average" only say something about how fast it grows.
          if ("m" === GROWTH[w[1]] && !/rate|grow/i.test(s.slice(m.index, m.index + m[0].length + 12))) continue;
          if (!found.includes(GROWTH[w[1]])) found.push(GROWTH[w[1]]);
        }
    }
    return found.slice(0, 4);
  };
  const tidy = s => s.replace(/, \(/g, " (").replace(/\bC\.\s?(?:[x\u00d7]\s?)?(?=[a-z]{4})/g, "C. ").replace(/\s[xX\u00d7]\s/g, " \u00d7 ").replace(/C\. hybrid (?=['A-Z])/g, "").replace(/\s+/g, " ").split(" - ")[0].replace(/ [xX\u00d7]?\s*$/, "").trim();
  const parents = "that|which|who|first|firstly|originated|raised|by|made|named|bloom\\w*|flower\\w*|on|in|with|is|was|were|has|having|and (?:first|was|is|has|originated|raised|registered)|from|as|grown|planted|crossed|at|about|around|selected|found|introduced|registered|imported|sent|growing|when|where|but|it|also|a|an|the|this|to|for";
  const named = s => /^(?:'|C\. |[A-Z\u00c0-\u024e])/.test(s) && (/[A-Z\u00c0-\u024e]/.test(s.replace(/\bC\. ?/g, "")) || /C\. [a-z]{4}.*\u00d7/.test(s));
  return text => {
    const t = " " + text.replace(/[\u2018\u2019\u00b4`]/g, "'").replace(/\s+/g, " ") + " ", bare = t.replace(/\s*\([^)]*\)/g, ""), f = {};
    // Who raised it, and where.
    let by = find(bare, "(?:[Oo]riginated|[Rr]aised|[Bb]red|[Hh]ybridi[sz]ed|[Dd]eveloped|[Oo]btained)(?:(?:,? and|,) ?\\w+){0,3} ?by ?(" + bit + "{3,140})");
    by = cut(by, "as|that|which|who|from|with|first|before|about|around|during|on|by|it|is|was|has|had|at|for|when|using|in (?:the )?(?:late |early )?(?:1[6-9]|20)\\d\\d\\w?|in the|and (?:registered|propagated\\w*|introduced|named|released|first|was|is|it)|a chance|a seedling|chance").replace(/^the (?:late )?/, "").replace(/,? (?:in|and|of)$/, "").replace(/,\s*(?:a|the|in \d+.*)$/, "").split(/\sC\. ?[a-z]/)[0].replace(/([a-z])of (?=[A-Z])/g, "$1 of ").replace(/\bAust$/, "Australia");
    if (/^[A-Z\u00c0-\u024e]/.test(by) && by.length < 95) f.by = by;
    // Its parents, or the variety that it mutated from.
    const wild = "(?:the |an? )?(?:old |well-known |unregistered |Japanese |Chinese |white |pink |red )?(?:cultivar |variety |seedling )?";
    let from = cut(find(t, "\\b[Ss]eed parent:?,? (" + bit + "{3,50}?)[;,.]? (?:and )?(?:the )?[Pp]ollen parent"), parents), pollen = cut(find(t, "[Pp]ollen parent:?,? (" + bit + "{3,50})"), parents);
    from = from && pollen && !/unknown/i.test(from + pollen) ? from + " \u00d7 " + pollen : cut(find(t, "(?:\\b[Pp]arent(?:s|age)?(?: are| were| is|:)?|\\b[Cc]ross (?:of|between)|[Ss]eed(?:ling|lings|s)? (?:of|from)(?: the cross(?: of| between)?)?|\\b[Hh]ybrid (?:of|between)) " + wild + "(" + bit + "{3,120})"), parents).replace(/ and (?=C\.|')/, " \u00d7 ");
    from = tidy(from).split(/, (?!\()/)[0];
    if (named(from) && !/unknown|\bcross\b|Nurser|\d{3}/i.test(from) && from.length < 90) f.from = from;
    const sport = tidy(cut(find(t, "\\b(?:[Ss]port|[Mm]utation|[Mm]utant|[Mm]utated) (?:of|from) " + wild + "(" + bit + "{2,70})"), parents)).split(/, (?!\()/)[0];
    if (named(sport) && sport.length < 60 && !/Nurser|\d{3}/.test(sport)) f.sport = sport;
    const sports = find(t, "\\bSports?(?: include| to)?:? ?((?:'[^']{2,40}(?:'s [^']{2,30})?'|(?:[A-Z][\\w.'-]+ ?){1,5})(?:(?:, | and |, and )(?:'[^']{2,40}'|(?:[A-Z][\\w.'-]+ ?){1,5}))*)(?=[.;(]| \\(|$| Chinese| Synonym| See| Ortho)");
    if (sports) f.sports = sports.split(/, and | and |, /).map(s => s.trim().replace(/^'|'?\.?$/g, "")).filter(s => s && !/\d/.test(s) && !/^(?:Synonym|Chinese|See|Colour|Orthographic)/.test(s)).slice(0, 8);
    f.first = find(t, "[Ff]irst (?:to )?(?:flower|bloom)\\w*[^.\\d]{0,14}((?:17|18|19|20)\\d\\d)");
    const count = t.match(/(?:^|[^\d.])(\d{1,3})(?:\s?[-\u2013~]\s?(\d{1,3})| to (\d{1,3}))? ?(?:petals|petal count)\b(?! and \d| surround)/) || t.match(/\b[Pp]etals (?:about |around |approx\w* |number )?(\d{1,3})(?:\s?[-\u2013~]\s?(\d{1,3}))?(?= |,)/);
    if (count && +count[1] > 3 && +count[1] < 250) f.petals = count[1] + (count[2] || count[3] ? "\u2013" + (count[2] || count[3]) : "");
    const wide = t.match(/(\d+(?:[.,]\d+)?)(?:\s*(?:cm)?\s*(?:-|\u2013|to|~)\s*(\d+(?:[.,]\d+)?))?\s*cm\.?\s*(?:in\s+)?(?:diameter|across|dia\b|diam|wide|in width)/i);
    if (wide && !/lea(?:f|ves)[^.]*$/i.test(t.slice(Math.max(0, wide.index - 70), wide.index)) && parseFloat(wide[1]) > 2 && parseFloat(wide[2] || wide[1]) < 25) f.wide = wide[1] + (wide[2] ? "\u2013" + wide[2] : "");
    f.growth = growth(bare);
    f.hardy = /\b(?:very|extremely|quite|cold|frost|winter)[\s-]+hardy|cold[\s-]+(?:resist|toler)/i.test(t);
    f.sun = /sun[\s-]+(?:toler|hardy|resist)|toler\w+ (?:of )?(?:full )?sun/i.test(t);
    f.leaves = /variegated (?:foliage|leaves|leaf)|(?:foliage|leaves)[^.;]{0,50}\bvariegat/i.test(t);
    const prizes = [...bare.matchAll(/((?:(?:[A-Z][\w-]+(?:'s)?|[A-Z]\.|of|the|for) ){0,7}(?:Award of (?:Garden )?Merit|First Class Certificate|Hall of Fame|Award|Medal|Trophy))\b/g)].map(m => m[1].replace(/^(?:(?:The|the|of|for|In|It|Received|Winner|Awarded|Won) )+/, "")).filter(p => p.split(" ").length > 1);
    if (prizes.length) f.prizes = [...new Set(prizes)].slice(0, 3);
    return f;
  };
})();
