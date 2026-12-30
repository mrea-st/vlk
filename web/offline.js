// A service worker that keeps the files of one version of the page, so that it opens without a network.
// The build writes VERSION and FILES before this: each file of the page, and its digest.
const NAME = `vlk-${VERSION}`;

// All files are kept, or none: where one is not of this version, the version before stays.
oninstall = (event) => {
  const files = Object.entries(FILES).map(
    ([name, integrity]) => new Request(name, { cache: "no-cache", integrity }),
  );
  event.waitUntil(caches.open(NAME).then((kept) => kept.addAll(files)));
};

// No page has files of the version before any more. The page that registered this one, which came from
// the network, takes its files from here now too: a newer version then waits for it as for any other. Where
// it is of another version, it asks for other addresses and still gets them from the network.
onactivate = (event) => {
  const isOld = (name) => name.startsWith("vlk-") && name !== NAME;
  const remove = async () => {
    const names = await caches.keys();
    await Promise.all(names.filter(isOld).map((name) => caches.delete(name)));
    await clients.claim();
  };
  event.waitUntil(remove());
};

onfetch = (event) => {
  const answer = async () => {
    const kept = await caches.open(NAME);
    const file = await kept.match(event.request, { ignoreSearch: true, ignoreVary: true });
    return file ?? fetch(event.request);
  };
  event.respondWith(answer());
};
